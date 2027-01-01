# sharper rigorous upper bound for P_y = sum_{p>y} 1/(p-1)^2: exact ceil sum over y<p<=N (sieve), tail 1/(N-1).
import sys, numpy as np
y=int(sys.argv[1]); N=int(sys.argv[2]); SC=10**30
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.flatnonzero(s); P=P[P>y]
tot=0
for p in P.tolist():
    q=(p-1)*(p-1); tot+=-((-SC)//q)
tot+=-((-SC)//(N-1))
print("y",y,"N",N,"primes",len(P),"P_y_up_sc",tot,"P_y_up",tot/SC)
