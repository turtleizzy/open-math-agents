import Dec28MarkedSeed
import Dec28SingleFactor
import Dec28MarkedResidue

/-! Reduction to the raw rational base at the odd primes. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D m t Y d : ℤ} {P : ℕ} {U : Vec ℤ} {V T : Eis}

def baseTop (n C D t : ℤ) := C+3*(t*B n C D (A n C D*t))^2

theorem Row.plain (w : Row n C D (A n C D*t) Y d T V U)
    (a : A n C D ≠ 0) : D*Y=baseTop n C D t := by
  apply mul_left_cancel₀ (pow_ne_zero 2 a)
  unfold baseTop
  linear_combination -w.base

def Cross (n k Y m : ℤ) := rawD n k * Y ≡ rawC n k [ZMOD m]

theorem Seed.cross (s : Seed n P k C D U) (b : D*Y=baseTop n C D t) (v : m∣t) :
    Cross n k Y m := by
  have h : D*Y ≡ C [ZMOD m] := by
    have c : (0:ℤ) ≡ t [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using v)
    rw [b]
    simpa [baseTop] using
      ((((c.symm.mul_right (B n C D (A n C D*t))).pow 2).mul_left 3).add_left C)
  unfold Cross rawD rawC
  rw [←s.chart.c,←s.chart.d,mul_assoc]
  exact h.mul_left _

theorem Cross.free {p : ℕ} (h : SafeRow n P k) (hp : p.Prime)
    (gt : 2<p) (le : p≤P) (c : Cross n k Y p) : ¬ (p:ℤ)∣Y^3-n := by
  intro d
  apply h.odd p hp gt le
  have e := (c.pow 3).sub_right (n*(rawD n k)^3)
  apply e.dvd_iff.mp
  rw [show (rawD n k*Y)^3-n*(rawD n k)^3=(rawD n k)^3*(Y^3-n) by ring]
  exact dvd_mul_of_dvd_right d _

theorem Cross.level {p : ℕ} (h : SafeRow n P k) (hp : p.Prime) (gt : 3<p)
    (pb : (p:ℤ)∣n) (c : Cross n k Y p) : Y ≡ 1 [ZMOD p] := by
  have hp2 : IsCoprime (p:ℤ) 2 := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    (fun d => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) d;omega)
  have cp : IsCoprime (p:ℤ) 256 := by simpa using hp2.pow_right (n:=8)
  have z : n ≡ 0 [ZMOD p] := Int.modEq_iff_dvd.mpr (by simpa using pb)
  have y := h.mark.level p hp gt pb
  have e := ((((y.pow 3).sub z).mul_left 4).mul_right Y).symm.trans c
  have g := e.trans ((y.pow 4).add ((z.mul_left 8).mul y))
  exact cancel_mod cp (by norm_num at g ⊢;exact g)

#print axioms Cross.level
#print axioms Cross.free

end ThreeCubesResearch.CubicBalance
