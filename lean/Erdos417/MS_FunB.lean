import Erdos417.MS_Fun
/-! Bounded search: least `S`-composed `n < B` with `φ n = d`, or 0 (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK

/-- exponents `e ≥ k+1`: `ph = φ(p^(k+1))`, `pj = p^(k+1)`; `f d' B'` is the search over the tail -/
def loopB (p : Nat) (f : Nat → Nat → Nat) (d B : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, ph, pj =>
    bif Nat.blt d ph then 0 else
      bif d % ph == 0 then
        optMin (scl pj (f (d / ph) ((B + pj - 1) / pj))) (loopB p f d B fuel (ph * p) (pj * p))
      else loopB p f d B fuel (ph * p) (pj * p)

def mSB : List Nat → Nat → Nat → Nat
  | [], d, B => bif d == 1 && Nat.blt 1 B then 1 else 0
  | p :: ps, d, B => bif Nat.ble B d then 0 else
      optMin (mSB ps d B) (loopB p (mSB ps) d B d (p - 1) p)

end Erdos417.MSK
