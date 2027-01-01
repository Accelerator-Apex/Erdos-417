# independent exact-rational recheck of I8 certificates in a JSON (I8_z3500 schema). usage: python -I check_certificate.py file.json
# I8 inequality (CertI8Room / i8_z.py): Str1+Str0+Advhat+((B0*SA0+Adv0hat+T0)/(W-B0*Sw-Adv0one))*Advone+T1+|kappa|*T0 < normD_rhohat
# Also checks: denominator > 0, all constants >= 0 where required, T0/T1 equal supfac-ceil * T_corr Z=3500 values, stored lhs/rhs match.
import json, sys, math
from fractions import Fraction as F
TC = json.load(open(sys.argv[2]))['constants']['Z=3500'] if len(sys.argv) > 2 else None
for i, c in enumerate(json.load(open(sys.argv[1]))['certificates']):
    K = {k: F(v) for k, v in c['constants'].items()}
    den = K['W'] - K['B0'] * K['Sw'] - K['Adv0one']
    lhs = K['Str1'] + K['Str0'] + K['Advhat'] + (K['B0'] * K['SA0'] + K['Adv0hat'] + K['T0']) / den * K['Advone'] + K['T1'] + abs(K['kappa']) * K['T0']
    ok = den > 0 and lhs < K['normD_rhohat'] and all(K[k] >= 0 for k in ('Advhat', 'Advone', 'Adv0hat', 'Adv0one', 'T0', 'T1'))
    same = lhs == F(c['check']['lhs']) and K['normD_rhohat'] == F(c['check']['rhs'])
    tl = ''
    if TC:
        SF = F(math.ceil(c['supfac'] * 1e6), 10**6); R = F(TC['tail_mass_bound']['value'])
        T0 = SF * R * F(TC['supXi0c_N1']); T1 = SF * R * (F(TC['S1hat_N1']) + F(TC['delta_max_allowed']) * F(TC['supP1_N1']))
        tl = ' tails=T_corr*supfac: %s (SF %s)' % (T0 == K['T0'] and T1 == K['T1'], SF)
        ok = ok and F(c['epsilon_delta']) <= F(TC['delta_max_allowed'])
    print('#%d %s %s eps %.5f: exact I8 %s, stored check reproduced %s, margin %.6f%s' % (i, c['nominal'], c['soft_walls'], float(F(c['epsilon_delta'])), 'PASS' if ok else 'FAIL', same, float(lhs / K['normD_rhohat']), tl))
