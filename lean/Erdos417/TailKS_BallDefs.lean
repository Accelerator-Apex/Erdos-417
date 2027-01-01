/-!
# Fixed-point complex ball arithmetic (computable part) — helper R7-A7

A ball `⟨re, im, r⟩ : CB` stands for the closed disc of centre `(re + im·i)/2^P` and radius `r/2^P`.
Everything here is computable on `Int`/`Nat` (kernel GMP-accelerated), for evaluation by `decide +kernel`.
Soundness is in `TailKS_Ball.lean`.
-/

namespace Erdos417.Ball

/-- precision (bits) -/
def P : Nat := 64

/-- the scale `2^P` -/
def SC : Nat := 2 ^ P

structure CB where
  re : Int
  im : Int
  r : Nat
deriving Repr

/-- upper bound of `‖centre‖·2^P` -/
def nb (a : CB) : Nat := a.re.natAbs + a.im.natAbs

/-- upper bound of `n / 2^P` (scaled back) -/
def rU (n : Nat) : Nat := n / SC + 1

def add (a b : CB) : CB := ⟨a.re + b.re, a.im + b.im, a.r + b.r⟩
def neg (a : CB) : CB := ⟨-a.re, -a.im, a.r⟩
def sub (a b : CB) : CB := ⟨a.re - b.re, a.im - b.im, a.r + b.r⟩

/-- rounded product -/
def mul (a b : CB) : CB :=
  ⟨(a.re * b.re - a.im * b.im) / (SC : Int), (a.re * b.im + a.im * b.re) / (SC : Int),
    rU (a.r * (nb b + b.r) + nb a * b.r) + 2⟩

/-- exact multiplication by an integer -/
def mulInt (k : Int) (a : CB) : CB := ⟨k * a.re, k * a.im, k.natAbs * a.r⟩

/-- division by a positive natural -/
def divNat (a : CB) (n : Nat) : CB := ⟨a.re / (n : Int), a.im / (n : Int), a.r / n + 3⟩

/-- multiplication by `i` -/
def mulI (a : CB) : CB := ⟨-a.im, a.re, a.r⟩

def zero : CB := ⟨0, 0, 0⟩
def one : CB := ⟨SC, 0, 0⟩

/-- `(Σ_{m<n} z^m/m!)` by term recurrence: state (index m, term t, sum s) -/
def expLoop (z : CB) : Nat → Nat → CB → CB → CB
  | 0, _, _, s => s
  | k + 1, m, t, s => expLoop z k (m + 1) (divNat (mul t z) (m + 1)) (add s t)

/-- factorial (local, computable) -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

/-- number of Taylor terms -/
def NT : Nat := 14

/-- remainder radius for `‖z‖ ≤ 1/2`, `NT` terms: `2^P · (NT+1)/(NT!·NT·2^NT)`, rounded up -/
def remR : Nat := SC * (NT + 1) / (fac NT * NT * 2 ^ NT) + 1

/-- repeated squaring -/
def sqIter (a : CB) : Nat → CB
  | 0 => a
  | j + 1 => let b := sqIter a j; mul b b

/-- halving count -/
def halv (w : CB) : Nat := Nat.log2 ((nb w + w.r) / SC) + 3

/-- complex exponential of a ball -/
def bexp (w : CB) : CB :=
  let s := halv w
  let z := divNat w (2 ^ s)
  if 2 * (nb z + z.r) ≤ SC then
    let t := expLoop z NT 0 one zero
    sqIter ⟨t.re, t.im, t.r + remR⟩ s
  else ⟨0, 0, 3 ^ ((nb w + w.r) / SC + 1) * SC⟩

end Erdos417.Ball
