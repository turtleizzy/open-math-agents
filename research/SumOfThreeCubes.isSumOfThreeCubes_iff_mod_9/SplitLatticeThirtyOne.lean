import SplitLatticePrimeCofactor

/-! Prime-cofactor cancellation on an ordinary denominator-31 branch.
The two residual roots are integral and strictly half-integral, respectively. -/

namespace ThreeCubesResearch.SplitLatticeThirtyOne

open IntegralSecant

def direction : Vector := ![-1,-1,4]
def anchor (t : ℤ) : Vector := ![-29+86*t,36-238*t+344*t^2,20-119*t+172*t^2]
def residue (t : ℤ) := -537+3084*t-4644*t^2
def input (t : ℤ) := onLine (anchor t) direction (residue t) 31
def half (t : ℤ) := onLine (anchor t) direction 3 2

theorem primes : Nat.Prime 31 ∧ 31%3=1 ∧ 31%9=4 ∧ Nat.Prime 2 ∧ total direction=31*2 := by
  decide +kernel

theorem intersections (t z d : ℤ) : total (onLine (anchor t) direction z d)-total (anchor t)*d^3=
    (31*z-residue t*d)*(2*z^2-3*z*d) := by
  simp [total,onLine,anchor,direction,residue];ring

theorem point (t : ℤ) : total (input t)=31^3*total (anchor t) ∧
    total (half t)=2^3*total (anchor t) ∧ ¬(2:ℤ)∣half t 0 := by
  refine ⟨?_,?_,?_⟩
  · change total (onLine (anchor t) direction (residue t) 31)=_
    linear_combination intersections t (residue t) 31
  · change total (onLine (anchor t) direction 3 2)=_
    linear_combination intersections t 3 2
  · simp [half,onLine,anchor,direction]

def core (q : ℤ) := 349222106441584171584*q^6+2982876160389643728*q^5+
  10372410301678956*q^4+18425530858167*q^3+17206511184*q^2+7660494*q+1121

theorem core_value (q : ℤ) : total (anchor (-243*q))=27*core q := by
  simp [total,anchor,core];ring

theorem core_forbidden (q : ℤ) : core q≡5 [ZMOD 9] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-38802456271287130176*q^6-331430684487738192*q^5-1152490033519884*q^4-
    2047281206463*q^3-1911834576*q^2-851166*q-124,?_⟩
  unfold core;ring

theorem ordinary (j : ℤ) (i : Fin 3) : ¬(31:ℤ)∣input (-3763690191*j) i := by
  have arg : -3763690191*j=31*(-121409361*j) := by ring
  have h (f : ℤ) (x : ℤ) (cop : ¬(31:ℤ)∣x) : ¬(31:ℤ)∣31*f+x := by omega
  rw [arg]
  let s := -121409361*j
  change ¬(31:ℤ)∣input (31*s) i
  fin_cases i
  · change ¬(31:ℤ)∣input (31*s) 0
    rw [show input (31*s) 0=31*(4644*31*s^2-418*s)-362 by simp [input,onLine,anchor,direction,residue];ring]
    exact h _ (-362) (by decide)
  · change ¬(31:ℤ)∣input (31*s) 1
    rw [show input (31*s) 1=31*(15308*31*s^2-10462*s)+1653 by simp [input,onLine,anchor,direction,residue];ring]
    exact h _ 1653 (by decide)
  · change ¬(31:ℤ)∣input (31*s) 2
    rw [show input (31*s) 2=31*(-13244*31*s^2+8647*s)-1528 by simp [input,onLine,anchor,direction,residue];ring]
    exact h _ (-1528) (by decide)

theorem primitive (j : ℤ) : IsCoprime (input (-3763690191*j) 0) (input (-3763690191*j) 1) := by
  let t := -3763690191*j
  let H := 243*j*(3030640*t-1026768)
  refine ⟨379+H*(704168*t-260621),83+H*(-213624*t-47705),?_⟩
  simp [input,onLine,anchor,direction,residue,t,H];ring

theorem prime_cancellation (bound : ℤ) : ∃ m : ℤ, ∃ X A H : Vector,
    bound < m ∧ m≡5 [ZMOD 9] ∧ total X=31^3*(27*m) ∧ IsCoprime (X 0) (X 1) ∧
    (∀ i, ¬(31:ℤ)∣X i) ∧ total A=27*m ∧ total H=2^3*(27*m) ∧ ¬(2:ℤ)∣H 0 := by
  let j := |bound|+1
  let q := 15488437*j
  let t := -243*q
  have spec : t= -3763690191*j := by dsimp [t,q];ring
  have eq : total (anchor t)=27*core q := core_value _
  have qp : 0<q := by dsimp [q,j];positivity
  have large : bound < core q := by
    have b := le_abs_self bound
    have qb : bound < q := by dsimp [q,j];linarith [abs_nonneg bound]
    unfold core
    linarith [pow_nonneg qp.le 2,pow_nonneg qp.le 3,pow_nonneg qp.le 4,pow_nonneg qp.le 5,
      pow_nonneg qp.le 6]
  obtain ⟨source,other,halfden⟩ := point t
  exact ⟨core q,input t,anchor t,half t,large,core_forbidden q,source.trans (by rw [eq]),
    spec ▸ primitive j,spec ▸ ordinary j,eq,other.trans (by rw [eq]),halfden⟩

theorem seed : (-362:ℤ)^3+1653^3+(-1528)^3=31^3*(27*1121) ∧
    (-29:ℤ)^3+36^3+20^3=27*1121 := by decide +kernel

end ThreeCubesResearch.SplitLatticeThirtyOne
