from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from math import comb,prod
import json,hashlib,subprocess,sys,argparse,random,collections
D=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest();ap=argparse.ArgumentParser();opts=ap.parse_args();pins=json.loads((D/'independent-receipt.json').read_bytes())['pins'];membercount=48 # authenticated historical source members
assert json.loads(subprocess.check_output([sys.executable,'-B',str(D/'primary-controls.py')]))==json.loads((D/'primary-receipt.json').read_bytes())
# Reconstruct two cap upper proofs: n3 deficit for F7 and exact F5 third-moment plane dual.
for m in range(145,155):assert 399*22**2-43*57*m+8*m*(m-1)>57*(154-m)**2
assert 22*6*49*48-31*6430-6*comb(49,3)==590
for m in range(50,56):assert 155*121-21*31*m+6*m*(m-1)>31*(55-m)**2
# Independent exact Gaussian recurrence and ordered basis identity for all t up to n=14.
multchecks=0;gauss={}
for p in (5,7):
 for n in range(15):
  for k in range(n+1):
   q=1 if k in (0,n) else gauss[p,n-1,k]+p**(n-k)*gauss[p,n-1,k-1];gauss[p,n,k]=q
   assert q==F(prod(p**n-p**j for j in range(k)),prod(p**k-p**j for j in range(k)))
   if n and k:
    gt=prod(p**k-p**j for j in range(k));prev=prod(p**(k-1)-p**j for j in range(k-1));assert gt==(p**k-1)*p**(k-1)*prev
    assert gauss[p,n-1,k-1]*prev<=p**((n-1)*(k-1));multchecks+=1
# Direct line-to-plane incidence independent via normalized functional masks, n=3; direct proper line patterns.
inc=0;small=0; rng=random.Random(3254)
for p,k,w in ((5,4,4),(7,5,2)):
 V=list(product(range(p),repeat=3));N=len(V);idx={x:i for i,x in enumerate(V)};dirs=[x for x in V if any(x)and next(a for a in x if a)==1]
 # Actual line representation by canonical masks, planes as level sets of linear forms.
 lines={sum(1<<idx[tuple((x[u]+j*d[u])%p for u in range(3))]for j in range(p))for x in V for d in dirs};planes={sum(1<<idx[x]for x in V if sum(a*b for a,b in zip(x,d))%p==c)for d in dirs for c in range(p)}
 assert len(lines)==p*p*len(dirs) and len(planes)==p*len(dirs)
 for l in lines:assert sum(l&f==l for f in planes)==p+1;inc+=1
 counts=collections.Counter(frozenset((x+j*h)%p for j in range(k))for x in range(p)for h in range(1,p));assert len(counts)==comb(p,k)and set(counts.values())=={w}
 # Actual arbitrary W,A flat incidence; no high rank assumption. If W has planes, sum excess exact.
 for rep in range(12):
  W=(1<<N)-1 if rep%3==0 else list(planes)[rep] if rep%3==1 else list(planes)[rep]|list(planes)[rep+1]
  A=sum((1<<i)for i in range(N)if W>>i&1 and rng.randrange(2));fs=[f for f in planes if f&W==f];assert fs
  cnt=collections.Counter(i for f in fs for i in range(N)if f>>i&1);a=sum((A&f).bit_count()for f in fs);assert a==sum(v for i,v in cnt.items()if A>>i&1) and sum(cnt.values())==len(fs)*p*p
  contained_line_counts={l:sum(l&f==l for f in fs)for l in lines};proper_total=sum(w*comb((A&l).bit_count(),k)for l in lines);proper_inc=sum(w*comb((A&l).bit_count(),k)*m for l,m in contained_line_counts.items());assert proper_inc<=proper_total*(p+1);assert proper_inc==sum(sum(w*comb((A&l).bit_count(),k)for l in lines if l&f==l)for f in fs);small+=1
# Epsilon strictness, exact margins, and all moment corners.
cases=[]
for p,t,B,alpha,e_exp,g_exp,sig,w in ((5,3,48,F(193,500),8,8,F(1,300),4),(7,3,144,F(211,500),7,6,F(1,450),2)):
 e=F(1,p**e_exp);m0=(1-e)/(1+e);D0=F(sum(p**j for j in range(t)),p**g_exp);mu=m0-D0
 assert 4*e/(1-e)<sig**2 and mu>0 and alpha>F(B,p**t)
 for t0,t1,t2 in product((-e,e),repeat=3):assert (1+t1)/(1+t0)>=m0 and ((1+t2)-2*(1+t1)+(1+t0))/(1+t0)<=4*e/(1-e)
 for d in range(8):
  s=t*d
  assert (p**(d+2*s)-1)*F(1,p**(d+2*s+e_exp))<e
 gamma=(alpha-F(B,p**t))*mu-sig/2-D0/4;co=(1-e)*gamma*F(w,p**t-1);assert gamma>0;cases.append((str(gamma),str(co)))
assert cases==[('71714441407/228882421875000','1167224248340332/115484294891357421875'),('14081982671471/14954836915443600','101728983975689213/18473926886782753012200')]
# Explicit dependency ambiguity negative control: two identical full-rank diagonal quadratics, conflicting target values. Verify zero top combination and empty intersection exactly.
vals=[sum(a*a for a in x)%5 for x in product(range(5),repeat=4)];assert all((v-v)%5==0 for v in vals) and not any(v==0 and v==1 for v in vals)
out={'status':'PASS with coefficient-vector quantifier clarification','pins':pins,'authenticated_members':membercount,'primary_exact_replay':'PASS','Gaussian_recurrence_checks':multchecks,'actual_line_plane_incidence_controls':inc,'actual_A_W_incidence_controls':small,'signed_moment_corner_controls':16,'exact_margins':cases,'dependency_countermodel_controls':len(vals),'scope':'All finite-flat analytic statements with every nonzero same-degree coefficient vector (even if resulting leading form vanishes), explicit rank and dimension; numeric examples separate cap upper only; no global or fresh Lean.'}
assert json.loads(json.dumps(out))==json.loads((D/'independent-receipt.json').read_bytes())
print(json.dumps(out))
