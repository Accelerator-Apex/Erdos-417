# D-O: Lean I8 (Theorem1Logic, Lemma 7**_U fixed functional) on a cert-format nominal WITH tails, following 0-0-0's eval7.py part (B)
# exactly (soft walls as cert_fam, H2*_cell(delta) union-level costs, e_bin = 0 so B0 = SA0 = Sw = Str0 = Str1 = 0), plus
# T0 = supfac * R * supXi0c and T1 = supfac * R * (S1hat + delta_T * supP1) from T_corr.json (supfac = sup_sigma |1 + R_soft| for K = 1).
# usage: check_certificate_classes.py cf.npz rel.npy|none Ztag out.json|- [delta]
# copy of the certificate script i8_z.py with PER-CELL error classes g['cls'] (mark_low_range.py): class 0 cells carry the
# relative error delta (H2*_cell), class 1 (rigorous interval, nominal = midpoint) relative error 1, class 2 (exact) error 0. So
# Adv0hat = delta a0[0] + a0[1], Adv0one = delta b0[0] + b0[1], Advhat = delta a1[0] + a1[1], Advone = delta b1[0] + b1[1].
import sys, os, math, json, hashlib, numpy as np
from fractions import Fraction as Fr
fn=sys.argv[1]; relf=sys.argv[2]; Ztag=sys.argv[3]; outj=sys.argv[4]
g=dict(np.load(fn)); SB=g['SB']+0.0025; sig=g['sig']; Ks=g['K']; Dw=float(g['dws'])
supf=1.0
if relf!='none':
    R=np.load(relf); sgr=np.arange(-1.5,4.501,0.05)
    def fac(K,k,s): return 1+np.interp(s,sgr,R[K-1,k].real)+1j*np.interp(s,sgr,R[K-1,k].imag)
    F0=np.array([fac(K,0,s) for K,s in zip(Ks,sig)]).real; F1=np.array([fac(K,1,s) for K,s in zip(Ks,sig)])
    UBfac=np.array([[fac(K,c//2,SB) for c in range(4)] for K in (1,2)])
    sg=np.arange(-5,6,0.01); supf=max(np.abs(fac(1,0,sg)).max(),np.abs(fac(1,1,sg)).max())
else:
    F0=np.ones(sig.size); F1=np.ones(sig.size,complex); UBfac=np.ones((2,4,SB.size))
UB=g['UB']*UBfac; wa=g['ww']*g['A']; f=g['f']
D0=g['KQ0'].sum(1)*Dw*F0; D1=g['KQ1'].sum(1)*Dw*F1
W=UB[:,0].sum().real-(wa*D0).sum(); Wf=UB[:,1].sum().real-(wa*f*D0).sum(); Z=UB[:,2].sum()-(wa*D1).sum(); Zf=UB[:,3].sum()-(wa*f*D1).sum()
rh=Wf/W; ph=Z/abs(Z); kap=abs(Z)/W; Dhat=abs((Zf-rh*Z)/ph)
KQ0=g['KQ0']*F0[:,None]; G1=g['KQ1']*(F1/ph)[:,None]-kap*KQ0
cls=g['cls'] if 'cls' in g else np.zeros(KQ0.shape,np.int8); af=np.abs(f-rh)
AA={}
for c in (0,1,2):
    m=(cls==c); c0=np.abs(wa)*Dw*(np.abs(KQ0)*m).sum(1); c1=np.abs(wa)*Dw*(np.abs(G1)*m).sum(1)
    AA[c]=((af*c0).sum(),c0.sum(),(af*c1).sum(),c1.sum())
a0,b0,a1,b1=AA[0]; a0I,b0I,a1I,b1I=AA[1]
print('class masses (b0): H %.4e  interval %.4e  exact %.4e'%(AA[0][1],AA[1][1],AA[2][1]))
TC=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','tail_constants.json')))['constants'][Ztag]
Rm=Fr(TC['tail_mass_bound']['value']); X0=Fr(TC['supXi0c_N1']); S1=Fr(TC['S1hat_N1']); P1=Fr(TC['supP1_N1']); DT=Fr(TC['delta_max_allowed'])
SF=Fr(math.ceil(supf*1e6),10**6)
T0=SF*Rm*X0; T1=SF*Rm*(S1+DT*P1); t0=float(T0); t1=float(T1)
def ok(d,tt0,tt1):
    den=W-d*b0-b0I
    if den<=0: return False
    e0=(d*a0+a0I+tt0)/den; return d*a1+a1I+(d*b1+b1I)*e0+tt1+kap*tt0<Dhat
def dmax(tt0,tt1):
    lo,hi=0.0,1.0
    if not ok(0.0,tt0,tt1): return -1.0
    for _ in range(200):
        d=(lo+hi)/2
        if ok(d,tt0,tt1): lo=d
        else: hi=d
    return lo
dm0=dmax(0,0); dm=dmax(t0,t1)
print("%s %s: W %.5f rho^ %.5f kappa %.4e |D| %.4e | T0 %.4e T1 %.4e (supfac %.4f) | I8 delta_max: no tail %.5f, WITH tail %.5f"%(
    os.path.basename(fn),os.path.basename(relf),W,rh,kap,Dhat,t0,t1,supf,dm0,dm),flush=True)
if outj!='-' and dm>0:
    delta=float(sys.argv[5]) if len(sys.argv)>5 else math.floor(dm*0.98*1e4)/1e4
    assert delta<=float(DT)
    REL=1e-8; absZ=float(np.abs(UB[:,2:4]).sum()+(np.abs(wa)*np.abs(g['KQ1']).sum(1)*Dw*np.abs(F1)*2).sum())
    def up(x): return Fr(math.ceil(x*(1+REL)*1e15),10**15) if x>0 else Fr(0)
    def dn(x): return Fr(math.floor(x*(1-REL)*1e15),10**15)
    def h(p):
        H=hashlib.sha256()
        with open(p,'rb') as fh:
            for ch in iter(lambda: fh.read(1<<24), b''): H.update(ch)
        return H.hexdigest()
    C=dict(W=dn(W),rhohat=Fr(rh),kappa=Fr(kap),B0=Fr(0),SA0=Fr(0),Sw=Fr(0),T0=T0,T1=T1,Str0=Fr(0),Str1=Fr(0),
           Adv0hat=up(delta*a0+a0I),Adv0one=up(delta*b0+b0I),Advhat=up(delta*a1+a1I),Advone=up(delta*b1+b1I),
           normD_rhohat=Fr(math.floor((Dhat-absZ*1e-12)*(1-REL)*1e25),10**25))
    e0=(C['B0']*C['SA0']+C['Adv0hat']+C['T0'])/(C['W']-C['B0']*C['Sw']-C['Adv0one'])
    lhs=C['Str1']+C['Str0']+C['Advhat']+e0*C['Advone']+C['T1']+abs(C['kappa'])*C['T0']
    assert lhs<C['normD_rhohat'], (float(lhs),float(C['normD_rhohat']))
    J=dict(nominal=os.path.basename(fn),soft_walls=os.path.basename(relf),epsilon_delta=str(Fr(delta)),e_bin=0,
           error_classes="cls: 0 delta, 1 interval (err 1), 2 exact (err 0)",lean_form="Lemma 7**_U fixed functional: k=1 rotated by arg Z, minus kappa*k0 (Theorem1Logic.lean I8); tails from T_corr.json x supfac",
           constants={k:str(v) for k,v in C.items()},check=dict(lhs=str(lhs),rhs=str(C['normD_rhohat']),lhs_float=float(lhs),rhs_float=float(C['normD_rhohat']),margin_ratio=float(lhs/C['normD_rhohat'])),
           delta_max_float_with_tail=dm,delta_max_float_no_tail=dm0,supfac=supf,
           files={os.path.basename(p):h(p) for p in (fn,relf,os.path.abspath(__file__)) if os.path.exists(p)})
    js=json.load(open(outj)) if os.path.exists(outj) else {"certificates":[]}
    js['certificates'].append(J); json.dump(js,open(outj,'w'),indent=1); print('appended to',outj,'delta',delta,'margin',float(lhs/C['normD_rhohat']))
