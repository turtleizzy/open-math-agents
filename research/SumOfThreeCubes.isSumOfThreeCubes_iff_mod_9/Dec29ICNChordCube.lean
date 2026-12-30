import Mathlib

/-! A direct cubic map to the Fermat equation shows that the
Vandermonde parameter cannot be a rational cube. -/
namespace ThreeCubesResearch.ICN.Chord
open Polynomial
set_option maxHeartbeats 1200000

def vand {R : Type*} [CommRing R] (u v : R) := (u-v)*(2*u+v)*(u+2*v)

private theorem no_root (x : ℚ) (h : x^3+6*x^2+3*x-1=0) : False := by
  have ht : IsIntegral ℤ x := by
    let f : Cubic ℤ := ⟨1,6,3,-1⟩
    refine ⟨f.toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
    simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    linear_combination h
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (a:ℚ)=x := IsIntegrallyClosed.isIntegral_iff.mp ht
  subst x
  have hz : a^3+6*a^2+3*a-1=0 := by exact_mod_cast h
  have h₂ := congrArg (Int.cast (R:=ZMod 2)) hz
  push_cast at h₂
  have test : ∀ a : ZMod 2, a^3+6*a^2+3*a-1≠0 := by decide
  exact test _ h₂

private def iso (a b : ℚ) := 9*a*b*(a+b)+vand a b

private theorem iso_ne (a b : ℚ) (hb : b ≠ 0) : iso a b ≠ 0 := by
  intro h
  unfold iso vand at h
  apply no_root (a/b)
  field_simp
  linear_combination h/2

theorem product_not_cube (a b r : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a+b ≠ 0) :
    a*b*(a+b) ≠ r^3 := by
  intro h
  have hr : r ≠ 0 := by
    intro e
    have ht := mul_ne_zero (mul_ne_zero ha hb) hc
    exact ht (by simpa [e] using h)
  have hs : a^2+a*b+b^2 ≠ 0 := by
    nlinarith [sq_nonneg (a+b),sq_pos_of_ne_zero ha,sq_nonneg b]
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) (iso a b) (iso b a)
    (6*r*(a^2+a*b+b^2)) (iso_ne _ _ hb) (iso_ne _ _ ha)
    (mul_ne_zero (mul_ne_zero (by norm_num) hr) hs)
  unfold iso vand
  linear_combination 216*(a^2+a*b+b^2)^3*h

theorem vand_not_cube (u v r : ℚ) (h : vand u v ≠ 0) : vand u v ≠ r^3 := by
  have he : vand u v=(u-v)*(u+2*v)*((u-v)+(u+2*v)) := by unfold vand;ring
  rw [he] at h ⊢
  have ht := left_ne_zero_of_mul h
  exact product_not_cube _ _ r (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht)
    (right_ne_zero_of_mul h)

#print axioms product_not_cube
#print axioms vand_not_cube
end ThreeCubesResearch.ICN.Chord
