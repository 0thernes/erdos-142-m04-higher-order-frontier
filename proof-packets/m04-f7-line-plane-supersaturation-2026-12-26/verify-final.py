from pathlib import Path
import json
from itertools import product,combinations,combinations_with_replacement
from math import comb
from collections import defaultdict
P=Path(__file__).parent; R=json.loads((P/"refined-envelope.json").read_text())
# Check all stored plane witnesses against actual affine proper APs.
pts=list(product(range(7),repeat=2)); idx={x:i for i,x in enumerate(pts)}
E={frozenset(idx[((x+t*a)%7,(y+t*b)%7)]for t in range(5))for x,y in pts for a,b in pts if a or b}
assert len(E)==1176
for r in R["plane"]:
 S=set(r["witness"]);assert len(S)==r["m"]
 assert sum(e<=S for e in E)==r["upper"] and r["upper"]>=r["lower"]
# Exact DP independent of stored attaining profiles.
profiles=defaultdict(dict)
for p in combinations_with_replacement(range(8),7):
 m=sum(p);j=sum(comb(k,2)for k in p);z=sum(comb(k,5)for k in p)
 profiles[m][j]=min(z,profiles[m].get(j,1177))
for r in R["plane"]:
 m=r["m"];dp={0:0}
 for i in range(8):
  nxt={}
  for a,b in dp.items():
   for c,d in profiles[m].items():
    if a+c<=comb(m,2):nxt[a+c]=min(nxt.get(a+c,1177),b+d)
  dp=nxt
 assert dp[comb(m,2)]==r["incidence_lower"]
 if m==25: assert r["lower"]==4 # independently checked by verify-m25.py
 else:
  recursive=(m*R["plane"][m-1]["lower"]+m-6)//(m-5) if m>23 else 0
  assert r["lower"]==max(0,m-22,r["incidence_lower"],recursive)
# Cube complete line AND ordered start/step check.
pts=list(product(range(7),repeat=3));idx={x:i for i,x in enumerate(pts)}
S=set(json.loads((P/"cube-witness.json").read_text())["witness"]); assert len(S)==104
dirs=[d for d in pts if any(d) and next(a for a in d if a)==1]
L={frozenset(idx[tuple((a+t*b)%7 for a,b in zip(x,d))]for t in range(7))for x in pts for d in dirs}
assert len(L)==2793 and max(len(S&l)for l in L)==4
ordered=0
for i in S:
 for d in pts[1:]:
  ordered+=1
  assert any(idx[tuple((a+t*b)%7 for a,b in zip(pts[i],d))]not in S for t in range(1,5))
# Verify deficit calculation and strict obstruction for each size.
for m,l,u in R["cube"]["deficit_rows"]:
 assert l==399*22**2-44*57*m+57*m+8*m*(m-1)
 assert u==57*(154-m)**2 and l>u
assert R["cube"]["upper"]==144
out={"plane_witnesses":50,"plane_witness_AP_membership_checks":50*len(E),"cube_ordered_start_step_checks":ordered,"cube_lines":len(L),"cube_witness_size":len(S),"cube_upper":144,"exact_plane_sizes":[r["m"]for r in R["plane"]if r["exact"]],"scope":"Exact direct witness verification and incidence DP. verify-m25.py separate exhaustive finite normal-form proof. No claim optimal cube."}
assert json.loads(json.dumps(out))==json.loads((P/'final-replay.json').read_text())
print(out)
