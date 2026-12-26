from fractions import Fraction as F
from math import comb,prod
import json
cases=[(5,3,48,F(193,500),8,8,F(1,300),4),(7,3,144,F(211,500),7,6,F(1,450),2)]
out=[]
for p,t,B,a,e_exp,g_exp,sig,w in cases:
 q=p**t;e=F(1,p**e_exp);m=(1-e)/(1+e);D=F(sum(p**j for j in range(t)),p**g_exp);mu=m-D
 assert 4*e/(1-e)<sig*sig and mu>0
 k=F(B,q);gamma=(a-k)*mu-sig/2-D/4;assert gamma>0
 coefficient=(1-e)*gamma*F(w,q-1)
 out.append(dict(p=p,t=t,cap=B,alpha=str(a),epsilon=str(e),Delta=str(D),mu=str(mu),sigma_upper=str(sig),gamma=str(gamma),ordered_AP_coefficient=str(coefficient),scope='conditional on reviewed finite cap upper, high rank and dimension'))
checks=0
for p in [5,7]:
 for t in range(1,7):
  q=p**t;B=prod(q-p**i for i in range(t));pre=prod(p**(t-1)-p**i for i in range(t-1));assert B==(q-1)*p**(t-1)*pre
  for n in range(t,t+7):
   N=p**n;mult=F(prod(p**(n-1)-p**i for i in range(t-1)),pre);assert mult.denominator==1 and mult<=F((N//p)**(t-1),pre)
   # Multiplicity bound yields exactly these prefactors; verify rational cancellation.
   assert F(p**(t-1)*pre,B)==F(1,q-1)
   assert F(p**(t-1)*pre,q*B)==F(1,q*(q-1));checks+=1
print(json.dumps({'cases':out,'multiplicity_identity_controls':checks,'scope':'analytic conditional flat terminal; no global claim'},indent=2))