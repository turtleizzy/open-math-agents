import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Cyclic cubics supplied by the reciprocal rows. -/
namespace ThreeCubesResearch.GUShanks
open Polynomial

section
variable {K : Type*} [CommRing K]

def value (g r l : K) := l*g*r-g^3-r^3
def middle (g r l : K) := (g+r)*l-3*(g^2-g*r+r^2)
def pol (g r l : K) : Cubic K := ⟨1,-l,middle g r l,-value g r l⟩
def F (g r l x : K) := x^3-l*x^2+middle g r l*x-value g r l

theorem discr (g r l : K) :
    (pol g r l).discr=((g-r)*(l^2-3*middle g r l))^2 := by
  unfold Cubic.discr pol middle value
  dsimp
  ring

theorem positive_form (g r l : K) :
    4*(l^2-3*middle g r l)=(2*l-3*(g+r))^2+27*(g-r)^2 := by
  unfold middle
  ring

theorem eval_g (g r l : K) : F g r l g=(r-g)^3 := by
  unfold F middle value
  ring

theorem eval_r (g r l : K) : F g r l r=(g-r)^3 := by
  unfold F middle value
  ring

theorem root_iff (g r l x : K) : (pol g r l).toPoly.IsRoot x ↔ F g r l x=0 := by
  unfold Polynomial.IsRoot pol Cubic.toPoly F
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]
  rw [show 1*x^3+-l*x^2+middle g r l*x+ -value g r l=
      x^3-l*x^2+middle g r l*x-value g r l by ring]

end

theorem cycle_roots {K : Type*} [Field K] {g r l x : K} (ne : g≠r) (h : F g r l x=0) :
    let y := g-(g-r)^2/(x-r)
    let z := r-(g-r)^2/(x-g)
    F g r l y=0 ∧ F g r l z=0 ∧ x+y+z=l := by
  have hg : x-g≠0 := sub_ne_zero.mpr (by
    rintro rfl
    rw [eval_g] at h
    exact pow_ne_zero 3 (sub_ne_zero.mpr ne.symm) h)
  have hr : x-r≠0 := sub_ne_zero.mpr (by
    rintro rfl
    rw [eval_r] at h
    exact pow_ne_zero 3 (sub_ne_zero.mpr ne) h)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [show F g r l (g-(g-r)^2/(x-r))=(r-g)^3*F g r l x/(x-r)^3 by
          unfold F middle value; field_simp; ring,h,mul_zero,zero_div]
  · rw [show F g r l (r-(g-r)^2/(x-g))=(g-r)^3*F g r l x/(x-g)^3 by
          unfold F middle value; field_simp; ring,h,mul_zero,zero_div]
  apply sub_eq_zero.mp
  rw [show x+(g-(g-r)^2/(x-r))+(r-(g-r)^2/(x-g))-l=F g r l x/((x-g)*(x-r)) by
        unfold F middle value; field_simp; ring,h,zero_div]

variable {g r l : ℤ} {x : ℚ}

private theorem integral (h : F (g:ℚ) r l x=0) : ∃ y : ℤ, (y:ℚ)=x := by
  have hi : IsIntegral ℤ x := by
    refine ⟨(pol g r l).toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
    simp only [pol,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    unfold F middle value at h
    unfold middle value
    push_cast
    linear_combination h
  exact IsIntegrallyClosed.isIntegral_iff.mp hi

private theorem bound (hn : value g r l≠0) (h : F (g:ℚ) r l x=0) : |x|≤|(↑(value g r l:ℤ):ℚ)| := by
  obtain ⟨y,rfl⟩ := integral h
  have hy : F g r l y=0 := by
    unfold F middle value at h ⊢
    exact_mod_cast h
  obtain ⟨z,hz⟩ : y∣value g r l := ⟨y^2-l*y+middle g r l,by
    unfold F at hy
    linear_combination -hy⟩
  have nz : z≠0 := right_ne_zero_of_mul (show y*z≠0 from hz ▸ hn)
  have h₁ : 1≤ |z| := by have hp := abs_pos.mpr nz; omega
  have h₂ : |y|≤|value g r l| := by
    rw [hz,abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) h₁
  exact_mod_cast h₂

theorem irreducible (hn : value g r l≠0) (ne : g≠r) (hl : 3*|value g r l|< |l|) :
    Irreducible (pol (g:ℚ) r l).toPoly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Cubic.natDegree_of_a_ne_zero (by simp [pol])]
    decide
  intro x hx
  have h := (root_iff ..).mp hx
  obtain ⟨hy,hz,e⟩ := cycle_roots (show (g:ℚ)≠r by exact_mod_cast ne) h
  have b := bound hn h
  have c := bound hn hy
  have d := bound hn hz
  have t : 3*|(↑(value g r l:ℤ):ℚ)| < |(l:ℚ)| := by exact_mod_cast hl
  rcases abs_cases (l:ℚ) with a|a
  · linarith [le_abs_self x,le_abs_self (↑g-((↑g:ℚ)-r)^2/(x-r)),
      le_abs_self (↑r-((↑g:ℚ)-r)^2/(x-g))]
  linarith [neg_le_abs x,neg_le_abs (↑g-((↑g:ℚ)-r)^2/(x-r)),
    neg_le_abs (↑r-((↑g:ℚ)-r)^2/(x-g))]

#print axioms discr
#print axioms cycle_roots
#print axioms irreducible
end ThreeCubesResearch.GUShanks
