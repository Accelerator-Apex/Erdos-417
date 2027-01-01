# low_range_exact/mark_low_range.py: low-U (Q <= 2.5e8) level-2 deletion cells of a FULL nominal (after l2cal_cz -> asm3_cz -> add_family_tail)
# replaced by RIGOROUS data, with a per-cell class for check_certificate_classes.py:
#   class 2 (E, exact): bottom v in the exact table: KQ = k(w_j) q_ex (q_ex = exact merged 1/Q-mass / total 1/Q-mass over the cell), error 0;
#   class 1 (I, interval): other bottoms: true q in [0, 1], so KQ = k(w_j)/2 (midpoint) with |relative error| <= 1;
#   class 0 (H): everything else (cells with U_j > UCUT, level-3 rows, family rows): unchanged, error delta (E417 / calibration).
# Low cells = original level-2 data rows (lvl 2, ii >= 0), grid points UC <= U_j <= UCUT, UCUT = 2.91, so that the whole cell window
# [U_j - 0.05, U_j + 0.05) lies below lnln(2.5e8) = 2.9619 (the exact table covers Q in (3500, 2.5e8]); fine bins used: centres in
# [U_j - 0.05, U_j + 0.05) n [UC, 2.96). Grid points U_j < UC stay 0 (nominal convention: q = 0 there).
# usage: python -I mark_low_range.py full_in.npz out.npz [exact_table.npz [rest=I|rest=H]]   (cwd = low_range_exact; needs bottoms.npz)
#   rest=H: bottoms NOT in the exact table keep their calibrated cells and class 0 (E417 content) instead of the interval.
import numpy as np, math, sys
rho = 0.5425985860984710; lam = math.log(1/rho); gam = 0.3234575341913807; b = math.log(gam/lam) + lam/2; a1 = 2*math.log(2) - 1
g = dict(np.load(sys.argv[1])); out = sys.argv[2]; E = np.load(sys.argv[3]) if len(sys.argv) > 3 else None; REST = sys.argv[4] if len(sys.argv) > 4 else 'rest=I'
assert REST in ('rest=I', 'rest=H')
UCUT = 2.91; UHI = 2.96
# ---- kernel tables, verbatim from deletion_tail.py
YG=np.arange(-12,14,0.02); FY=np.exp(b*YG-lam*YG**2/2); EY=np.exp(-2j*np.pi*YG)
SGT=np.arange(-5.0,4.0001,0.01); WG=np.arange(0,30.0001,0.05); dw=0.05
tab={}
for Kk in (1,2):
    r=gam*rho**Kk*np.exp(-lam*(YG-Kk))/lam
    RW=r[None,:]*np.exp(-np.outer(WG,r))
    T0=np.empty((SGT.size,WG.size)); T1=np.empty((SGT.size,WG.size),complex)
    for i,s in enumerate(SGT):
        gF=FY*np.exp(-np.exp(-lam*(YG-s)))*0.02
        T0[i]=RW@gF; T1[i]=RW@(gF*EY)
    tab[Kk]=(T0,T1)
def kern(Kk,s):
    T0,T1=tab[Kk]; x=(s-SGT[0])/0.01; i=int(min(max(math.floor(x),0),SGT.size-2)); t=x-i
    return (1-t)*T0[i]+t*T0[i+1],(1-t)*T1[i]+t*T1[i+1]
sl = slice(0, WG.size, 2)
UC = float(g['UC']); cen = 2.0 + 0.005*(np.arange(200) + 0.5)
ev = {}
if E is not None:
    assert int(E['Qlo']) == 3500 and int(E['Qhi']) == 250000000, 'exact table must cover exactly (3500, 2.5e8]'
    ev = {int(v): k for k, v in enumerate(E['v'].tolist())}
bt = np.load('bottoms.npz'); rv = dict(zip(bt['row'].tolist(), bt['v'].tolist()))
nK = g['KQ0'].shape[1]; cls = np.zeros(g['KQ0'].shape, np.int8)
stat = {1: [0, 0.0, 0.0], 2: [0, 0.0, 0.0]}; qmax = 0.0
for r in np.nonzero((g['ii'] >= 0) & (g['lvl'] == 2))[0].tolist():
    if r not in rv: continue
    v = rv[r]
    if REST == 'rest=H' and v not in ev: continue
    v0 = (lam/gam)*math.exp(lam*(g['sig'][r] - 1)); Db = a1*v0
    k0, k1 = kern(int(g['K'][r]), float(g['sig'][r])); k0 = k0[sl]; k1 = k1[sl]
    U = Db + 0.1*np.arange(nK); js = np.nonzero((U >= UC) & (U <= UCUT))[0]
    if js.size == 0: continue
    qmax = max(qmax, float(np.max(g['KQ0'][r, js]/k0[js])))
    wa = g['ww'][r]*g['A'][r]; o0 = g['KQ0'][r].sum(); o1 = g['KQ1'][r].sum()
    for j in js.tolist():
        if v in ev:
            sel = (cen >= U[j] - 0.05) & (cen < U[j] + 0.05) & (cen >= UC) & (cen < UHI)
            q = E['M'][ev[v]][sel].sum()/E['T'][sel].sum(); c = 2
        else: q = 0.5; c = 1
        stat[c][0] += 1; stat[c][1] += wa*g['KQ0'][r, j]*0.1; stat[c][2] += wa*k0[j]*q*0.1
        g['KQ0'][r, j] = k0[j]*q; g['KQ1'][r, j] = k1[j]*q; cls[r, j] = c
    n0 = g['KQ0'][r].sum(); n1 = g['KQ1'][r].sum()
    g['d0'][r] *= (n0/o0 if o0 else 1.0); g['d1'][r] *= (n1/o1 if o1 else 1.0)
print('kernel check: max (calibrated KQ0 / recomputed k0) over low cells = %.4f (a calibrated probability; must be ~<= 1.03)' % qmax)
for c, nm in ((2, 'exact'), (1, 'interval')):
    print('%-8s cells %6d: low-U k0 deletion mass calibrated %.6f -> new nominal %.6f' % (nm, stat[c][0], stat[c][1], stat[c][2]))
g['cls'] = cls; np.savez(out, **g)
