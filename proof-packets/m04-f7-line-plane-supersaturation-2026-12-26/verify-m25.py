import json
from pathlib import Path
from itertools import combinations,product,combinations_with_replacement
from math import comb
from collections import Counter
P=Path(__file__).parent;R=json.loads((P/"result.json").read_text())
pts=list(product(range(7),repeat=2))
lines=sorted({tuple(sorted((7*((x+t*a)%7)+(y+t*b)%7)for t in range(7))) for x,y in pts for a,b in [(1,j)for j in range(7)]+[(0,1)]})
bits=lambda S:sum(1<<i for i in S)
lm=[bits(l)for l in lines]
# cost3 implies exact three pairwise disjoint retained five-point lines in
# three different directions, by hitting number >=3 (remove two points can't reach 22).
# Verify all abstract direction occupancy profiles with cost <=3 and pair total.
ps=[(v,sum(comb(k,2)for k in v),sum(comb(k,5)for k in v)) for v in combinations_with_replacement(range(8),7)if sum(v)==25 and sum(comb(k,5)for k in v)<=3]
surv=[]
def dfs(j,start,h,z,L):
 if j==8:
  if h==300 and z<=3:surv.append(L)
  return
 for i in range(start,len(ps)):
  v,d,e=ps[i]
  if h+d<=300 and z+e<=3:dfs(j+1,i,h+d,z+e,L+[v])
dfs(0,0,0,0,[])
assert len(surv)==1
assert Counter(surv[0])=={(0,4,4,4,4,4,5):3,(1,4,4,4,4,4,4):5}
# Affine normal form: nonconcurrent or concurrent three lines, normalized
# to y=0,x=0,x+y=t with t=1 or 0. Their pairwise intersections
# cannot be retained by either line since the three AP edges disjoint.
# Empty lines parallel to respective L_i: all 6^3 choices, plus all
# choices of extra omitted points on L_i if two empty intersections coincide.
best=1177;hist=Counter();witness=None; counts=Counter()
for t in (0,1):
 L=[{7*x+y for x,y in pts if y==0},{7*x+y for x,y in pts if x==0},{7*x+y for x,y in pts if (x+y)%7==t}]
 cross=set().union(*(a&b for a,b in combinations(L,2)))
 for a,b,c in product(range(7),repeat=3):
  if a==0 or b==0 or c==t:continue
  empty={7*x+y for x,y in pts if y==a or x==b or (x+y)%7==c}
  allowed=[sorted(l-empty-cross) for l in L]
  if any(len(v)<5 for v in allowed):continue
  choices=[list(combinations(v,5))for v in allowed]
  for E in product(*choices):
   fixed=set().union(*(set(e)for e in E))
   assert len(fixed)==15 and not fixed&empty
   excluded=empty|(set().union(*L)-fixed)
   remain=sorted(set(range(49))-excluded-fixed)
   if len(remain)<10:continue
   counts["feasible_normal_forms"]+=1
   base=bits(fixed)
   for extra in combinations(remain,10):
    S=base|bits(extra)
    z=sum(comb((S&l).bit_count(),5)for l in lm)
    hist[z]+=1
    if z<best:best=z;witness=[i for i in range(49)if S>>i&1]
   counts["candidate_completions"]+=comb(len(remain),10)
assert sum(hist.values())==counts["candidate_completions"] and best>3
# Improvements to standard incidence bound, from contradiction only for 25.
R["plane"][25]["lower"]=4
for m in range(26,50):
 R["plane"][m]["lower"]=max(R["plane"][m]["lower"],(m*R["plane"][m-1]["lower"]+m-6)//(m-5))
for x in R["plane"]:x["exact"]=x["lower"]==x["upper"]
out={"profile_multiset":surv[0],"normal_form_candidates":counts["candidate_completions"],"feasible_normal_forms":counts["feasible_normal_forms"],"normal_form_minimum":best,"histogram":dict(sorted(hist.items())),"best_normal_form_witness":witness,"improved_m25_lower":4}
assert json.loads(json.dumps(out))==json.loads((P/'m25-refinement.json').read_text())
assert json.loads(json.dumps(R))==json.loads((P/'refined-envelope.json').read_text())
print(out["normal_form_minimum"],out["normal_form_candidates"])
