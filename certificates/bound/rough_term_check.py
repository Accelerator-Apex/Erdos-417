# second, independent P_y upper bound: segmented bytearray sieve, exact Fractions per segment, tail 1/(N-1).
import sys
from fractions import Fraction
y=int(sys.argv[1]); N=int(sys.argv[2])
r=int(N**.5)+1
small=bytearray([1])*(r+1); small[0]=small[1]=0
for i in range(2,int(r**.5)+1):
    if small[i]: small[i*i::i]=bytearray(len(small[i*i::i]))
base=[i for i in range(2,r+1) if small[i]]
SEG=1<<22; tot=0; SC=10**32  # ceil at scale 1e32, different from the other script
lo=2
while lo<=N:
    hi=min(lo+SEG-1,N); seg=bytearray([1])*(hi-lo+1)
    for p in base:
        if p*p>hi: break
        st=max(p*p,((lo+p-1)//p)*p)
        seg[st-lo::p]=bytearray(len(seg[st-lo::p]))
    for i,v in enumerate(seg):
        if v:
            p=lo+i
            if p>y: tot+=-((-SC)//((p-1)*(p-1)))
    lo=hi+1
tot+=-((-SC)//(N-1))
print("P_y upper (scale 1e32):",tot,"=",tot/SC)
