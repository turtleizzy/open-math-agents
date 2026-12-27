import Dec27EqFactor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int

/-! Local obstruction at three for a cubic in the square-part construction. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

/-- A cubic with leading coefficient of valuation one and all other
coefficients divisible by three has no pole at three at an integer value. -/
theorem valuation {w u t v d : ℤ} (hw : ¬3∣w) (hd : IsCoprime v d)
    (h : w*t*d^3=3*(2*w*v^3+d*u)) : 3 ∣ t := by
  have dn : ¬3∣d := by
    rintro ⟨k,hk⟩
    have m : 3 ∣ 2*w*v^3 := by
      refine ⟨3*w*t*k^3-k*u,?_⟩
      rw [hk] at h
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      linear_combination -h
    have hv := Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd m).resolve_left
        (fun f => hw ((Int.prime_three.dvd_or_dvd f).resolve_left (by decide))))
    apply Int.prime_three.not_isUnit
    exact (hd.of_isCoprime_of_dvd_left hv).isUnit_of_dvd ⟨k,hk⟩
  have g : 3∣w*t*d^3 := ⟨_,h⟩
  exact (Int.prime_three.dvd_or_dvd ((Int.prime_three.dvd_or_dvd g).resolve_right
    (fun f => dn (Int.prime_three.dvd_of_dvd_pow f)))).resolve_left hw

theorem rational_valuation {w j k t B : ℤ} (c : ℚ) (hw : ¬3∣w)
    (h : (w:ℚ)*t=3*(2*w*c*(c^2+B*c+(B:ℚ)^2)+j+k*c)) : 3∣t := by
  have nz : (c.den : ℚ)≠0 := by exact_mod_cast c.den_ne_zero
  let v := c.num
  let d : ℤ := c.den
  apply valuation (v:=v) (d:=d) (w:=w) (u:=2*w*v*(B*v+B^2*d)+j*d^2+k*v*d) hw
    c.isCoprime_num_den
  have h' : (w:ℚ)*t*d^3=3*(2*w*(v:ℚ)^3+(d:ℚ)*
      (2*w*(v:ℚ)*(B*v+(B:ℚ)^2*d)+j*(d:ℚ)^2+k*v*d)) := by
    unfold v d
    push_cast
    rw [←c.num_div_den] at h
    field_simp at h
    linear_combination h
  exact_mod_cast h'

#print axioms valuation
#print axioms rational_valuation

end ThreeCubesResearch.EqualTests
