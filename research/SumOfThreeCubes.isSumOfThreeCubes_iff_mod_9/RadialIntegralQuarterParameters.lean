module

public import RadialIntegralHalfParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.RadialIntegralQuarterParameters

public abbrev Small (s : ℤ) : Prop := s = -3 ∨ s = -1 ∨ s = 1 ∨ s = 3
public abbrev SignedDivisor27 (v : ℤ) : Prop :=
  v = -27 ∨ v = -9 ∨ v = -3 ∨ v = -1 ∨ v = 1 ∨ v = 3 ∨ v = 9 ∨ v = 27

private theorem little : ∀ (i : Fin 40) (j : Fin 24),
    let b : ℤ := i.val
    let a : ℤ := (j.val : ℤ)-21
    let s := 2*a+b
    0 < b → Small s → SignedDivisor27 (3*b*s^3-2*(s^2-3*a^2)^2) →
      a = 0 ∨ a = b ∨ 3*a = -b := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem cutoff {a b s : ℤ} (hs : Small s) (link : s=2*a+b) (hb : 40≤b) :
    3*b*s^3-2*(s^2-3*a^2)^2 < -27 := by
  have ha : a ≤ -18 := by rcases hs with h|h|h|h <;> omega
  have pq := mul_nonneg_of_nonpos_of_nonpos (show a≤0 by omega) (show a+10≤0 by omega)
  have f : s^2-3*a^2 ≤ -2*b := by
    rcases hs with h|h|h|h <;> rw [h] at link ⊢ <;> nlinarith
  have ff := mul_nonneg_of_nonpos_of_nonpos
    (show s^2-3*a^2+2*b≤0 by omega) (show s^2-3*a^2-2*b≤0 by omega)
  have bb := mul_nonneg (show 0≤b by omega) (show 0≤b-40 by omega)
  rcases hs with h|h|h|h <;> rw [h] at ff ⊢ <;> nlinarith

public theorem parameter_filter {a b : ℤ} (bpos : 0 < b) (hs : Small (2*a+b))
    (hv : SignedDivisor27 (3*b*(2*a+b)^3-2*((2*a+b)^2-3*a^2)^2)) :
    a = 0 ∨ a = b ∨ 3*a = -b := by
  by_cases large : 40≤b
  · have hh := cutoff hs rfl large
    rcases hv with h|h|h|h|h|h|h|h <;> omega
  · have bb : b.toNat < 40 := by omega
    have aa : (a+21).toNat < 24 ∧ 0≤a+21 := by
      rcases hs with h|h|h|h <;> omega
    have test := little ⟨b.toNat,bb⟩ ⟨(a+21).toNat,aa.1⟩
    dsimp only at test
    rw [Int.toNat_of_nonneg (by omega : 0≤b),
      Int.toNat_of_nonneg aa.2, show a+21-21=a by omega] at test
    exact test bpos hs hv


private theorem signed {v : ℤ} (hv : v ∣ 27) : SignedDivisor27 v := by
  have bounds := Int.natAbs_le_of_dvd_ne_zero hv (by decide : (27:ℤ)≠0)
  have lo : -27 ≤ v := by omega
  have hi : v ≤ 27 := by omega
  interval_cases v <;> revert hv <;> decide

/-- Only three preperiodic parameters can have a cubefree-level integral
fourth multiple. The input is the cleared duplication formula at the
first step and the necessary integer-product condition at the second. -/
public theorem quarter_parameters {a b c d n : ℤ}
    (ab : IsCoprime a b) (cd : IsCoprime c d) (bp : 0<b) (dp : 0<d)
    (cf : ∀ s : ℤ, s^3 ∣ n → IsUnit s)
    (first : d*(a^2+4*a*b+b^2)^2 = (d-c)*(b*(2*a+b)^3))
    (second : d*(2*c+d)^3 ∣ n*(c^2+4*c*d+d^2)^2) :
    a = 0 ∨ a = b ∨ 3*a = -b := by
  have cop : IsCoprime d ((c^2+4*c*d+d^2)^2) := by
    have h : IsCoprime d (c^2) := cd.symm.pow_right
    rw [show c^2+4*c*d+d^2=c^2+d*(4*c+d) by ring]
    exact (h.add_mul_left_right (4*c+d)).pow_right
  have dne : d ∣ n := cop.dvd_of_dvd_mul_right ((dvd_mul_right d _).trans second)
  have ss : Small (2*c+d) := RadialIntegralHalfParameters.four_values cd cf second
  let G := b*(2*a+b)^3
  let f := a^2+4*a*b+b^2
  have h0 : G ∣ d*f^2 := ⟨d-c,by simpa [G,f,mul_comm] using first⟩
  have sn : Small (2*a+b) := RadialIntegralHalfParameters.four_values ab cf
    (h0.trans (mul_dvd_mul_right dne (f^2)))
  have hg : G ∣ 9*d := by
    have h := (RadialIntegralHalfParameters.denominator (n:=d) ab).mp h0
    by_cases h3 : 3 ∣ 2*a+b
    · simpa [G,h3] using h
    · have g : G ∣ d := by simpa [G,h3] using h
      exact g.trans (dvd_mul_left _ _)
  let V := 3*G-2*f^2
  have line : V*d = (2*c+d)*G := by
    dsimp [V,G,f]
    linear_combination -2*first
  obtain ⟨k,hk⟩ := hg
  have vd : V ∣ 9*(2*c+d) := by
    refine ⟨k, mul_right_cancel₀ (by omega : d≠0) ?_⟩
    calc
      9*(2*c+d)*d = (2*c+d)*(9*d) := by ring
      _ = (2*c+d)*(G*k) := by rw [hk]
      _ = V*d*k := by rw [line]; ring
      _ = V*k*d := by ring
  have sd : 9*(2*c+d) ∣ (27:ℤ) := by
    rcases ss with h|h|h|h <;> rw [h] <;> norm_num
  apply parameter_filter bp sn
  have hv := signed (vd.trans sd)
  convert hv using 1
  dsimp [V,G,f]
  ring

end ThreeCubesResearch.RadialIntegralQuarterParameters
