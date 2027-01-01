import math
rho=0.5425985860984710; gam=0.3234575341913807
a=lambda i:(i+1)*math.log(i+1)-i*math.log(i)-1 if i>0 else 0.0
ar=[a(i)*rho**i for i in range(400)]; T=[sum(ar[m:]) for m in range(400)]
for k in range(22,36):
    c=[gam*rho**l*T[k+1-l] for l in range(k+1)]; print(k, '%.6e' % sum(c[1:]))
