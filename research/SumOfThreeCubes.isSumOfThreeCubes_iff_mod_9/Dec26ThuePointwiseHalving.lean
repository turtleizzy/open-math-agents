import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-! Algebra underlying prime removal by halving on a rational pair-sum plane. -/

namespace ThreeCubesResearch.Dec26ThuePointwiseHalving

theorem pair_sum_model (x y z : ℚ) :
    (36*(x+y)^2*(x-y))^2 = (-12*(x+y)*z)^3 +
      432*(x+y)^3*(4*(x^3+y^3+z^3)-(x+y)^3) := by ring

theorem positive_coefficient_identity (x y z : ℚ) :
    4*(x^3+y^3+z^3)-(x+y)^3=3*(x+y)*(x-y)^2+4*z^3 := by ring

theorem prime_denominator_persists {p x y z n : ℤ} (hp : Prime p)
    (h : x^3+y^3+z^3=n*p^3) (hz : ¬p∣z) : ¬p∣x+y := by
  intro hxy
  have hd : p∣x^3+y^3 := by
    rw [show x^3+y^3=(x+y)*(x^2-x*y+y^2) by ring]
    exact dvd_mul_of_dvd_left hxy _
  have ha : p∣x^3+y^3+z^3 := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl p) (by decide : 3 ≠ 0)) _
  exact hz (hp.dvd_of_dvd_pow ((dvd_add_right hd).mp ha))

theorem conjugation_obstruction {G : Type*} [AddCommGroup G]
    (c : G →+ G) (hc : ∀ t, c (c t)=t) (v : G) (hv : c v=v)
    (hn : v+v≠0) : ¬∃ t : G, t-c t=v := by
  rintro ⟨t, ht⟩
  have ht' := congrArg c ht
  rw [map_sub, hc, hv] at ht'
  apply hn
  calc
    v+v=(t-c t)+(c t-t) := congrArg₂ (·+·) ht.symm ht'.symm
    _ = 0 := by abel

theorem doubling_enters_formal (G : Type*) [AddCommGroup G] (P : G)
    (r t : ℕ) (hr : 0<r) (ho : addOrderOf P=2*r) :
    (r*(2*t+1)) • P ≠ 0 ∧ (2*(r*(2*t+1))) • P = 0 := by
  constructor
  · intro h
    have hf : addOrderOf P ∣ r*(2*t+1) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    rw [ho, Nat.mul_comm 2 r] at hf
    have he := Nat.dvd_of_mul_dvd_mul_left hr hf
    omega
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [ho, ← Nat.mul_assoc]
    exact dvd_mul_right _ _

theorem duplication_resultant (x b : ℚ) :
    let f := x^4-8*b*x
    let g := x^3+b
    (f-x*g)^3+729*b^3*g=729*b^4 := by dsimp; ring

#print axioms duplication_resultant
#print axioms pair_sum_model
#print axioms positive_coefficient_identity
#print axioms prime_denominator_persists
#print axioms conjugation_obstruction
#print axioms doubling_enters_formal

end ThreeCubesResearch.Dec26ThuePointwiseHalving
