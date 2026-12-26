from itertools import combinations,product,combinations_with_replacement
from pathlib import Path
from collections import defaultdict,Counter
from math import comb
import hashlib,json,sys
p=Path(__file__).parent; R=json.loads((p/'refined-envelope.json').read_text())
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h,n
# independent slope/intercept line model and omit-pair witness checks
pts=range(49); V=lambda i:divmod(i,7)
Ls=[frozenset(7*a+y for y in range(7)) for a in range(7)]+[frozenset(7*x+(b+m*x)%7 for x in range(7)) for m in range(7) for b in range(7)]
assert len(set(Ls))==56
edges={frozenset(l)-frozenset(omit) for l in Ls for omit in combinations(l,2)};assert len(edges)==1176
for row in R['plane']:
 S=set(row['witness']);assert len(S)==row['m']; assert sum(comb(len(S&L),5) for L in Ls)==row['upper']==sum(e<=S for e in edges)
# Independent profile recursion via seven labeled line bins compressed by sum and pair totals.
P={(0,0):0}
for j in range(7):
 Q={}
 for (s,pair),cost in P.items():
  for k in range(8):
   key=(s+k,pair+comb(k,2));v=cost+comb(k,5)
   if v<Q.get(key,9999):Q[key]=v
 P=Q
for row in R['plane']:
 m=row['m']; choices={pair:c for (s,pair),c in P.items() if s==m};limit=comb(m,2);D={0:0}
 for j in range(8):
  ND={}
  for a,b in D.items():
   for c,e in choices.items():
    if a+c<=limit and b+e<ND.get(a+c,9999):ND[a+c]=b+e
  D=ND
 assert D[limit]==row['incidence_lower']
 if m!=25:
  recursive=(m*R['plane'][m-1]['lower']+m-6)//(m-5) if m>23 else 0
  assert row['lower']==max(0,m-22,D[limit],recursive)
# independent direct DP multisets for cost<=3, count complete profiles with full sequence canonically.
profiles=[(x,sum(comb(k,2) for k in x),sum(comb(k,5) for k in x)) for x in combinations_with_replacement(range(8),7) if sum(x)==25 and sum(comb(k,5) for k in x)<=3]
solutions=[]
for z in combinations_with_replacement(range(len(profiles)),8):
 if sum(profiles[i][1] for i in z)==300 and sum(profiles[i][2] for i in z)<=3:solutions.append(Counter(profiles[i][0] for i in z))
assert solutions==[Counter({(0,4,4,4,4,4,5):3,(1,4,4,4,4,4,4):5})]
# Enumerate actual omitted points on three 5-lines rather than selecting retained 5-subsets.
H=Counter()
for t in (0,1):
 lines=[set(7*x for x in range(7)),set(y for y in range(7)),{7*x+(t-x)%7 for x in range(7)}]
 cross=set().union(*(a&b for a,b in combinations(lines,2)))
 for a,b,c in product(range(1,7),range(1,7),range(7)):
  if c==t:continue
  empty={i for i in pts if V(i)[1]==a or V(i)[0]==b or sum(V(i))%7==c}
  options=[]
  for L in lines:
   options.append([L-set(o) for o in combinations(L,2) if (empty|cross)&L<=set(o)])
  for retained in product(*options):
   S=set().union(*retained);assert len(S)==15
   remain=set(pts)-set().union(*lines)-empty
   for extra in combinations(sorted(remain),10):
    A=S|set(extra);assert len(A)==25
    H[sum(comb(len(A&l),5)for l in Ls)]+=1
assert min(H)==9 and sum(H.values())==8008
assert R['plane'][25]['lower']==4
# cube direct ordered AP check and exact incidence bound
V3=list(product(range(7),repeat=3)); idx={v:i for i,v in enumerate(V3)}; S=set(json.loads((p/'cube-witness.json').read_text())['witness']); assert len(S)==104
ordered=0
for i in S:
 for h in V3[1:]:
  assert not all(idx[tuple((a+j*b)%7 for a,b in zip(V3[i],h))] in S for j in range(1,5));ordered+=1
for m in range(145,155):assert 399*22**2-44*57*m+57*m+8*m*(m-1)>57*(154-m)**2
print(json.dumps({'status':'PASS','plane_profiles':50,'unique_edges':len(edges),'normal_form_count':sum(H.values()),'normal_form_min':min(H),'histogram':dict(sorted(H.items())),'cube_witness':len(S),'cube_ordered_checks':ordered,'cube_upper':144,'scope':'Independent finite witness and DP/normal-form/upper proof replay; exact lower/upper only'},indent=2))