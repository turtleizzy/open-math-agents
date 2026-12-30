import Dec29AGIDensity
import Mathlib

/-! Algebraic inputs for discarding collisions of Richmond denominators. -/
namespace ThreeCubesResearch.ICN.Reciprocal
open Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {K : Type*} [CommRing K]

def jAt (v s : K) := v^3+24*v*s^2+16*s^3
def hAt (v s : K) := -v^3+12*v*s^2+20*s^3

theorem richmond_quadratic (m u r : K) :
    AGI.Density.M m (-u) r = m^2 + 2*hAt u r*m + (jAt u r)^2 := by
  unfold AGI.Density.M AGI.Density.J hAt jAt
  ring

theorem richmond_lift (m u r : K) :
    AGI.Density.M m (-u) r = (m+32*r^3)*(m+8*r^3+24*u*r^2) +
      u^2*(u^4+48*u^2*r^2-2*m*u+32*u*r^3+576*r^4) := by
  unfold AGI.Density.M AGI.Density.J
  ring

private theorem jAt_change (u r : ℚ) :
    let k := (u+r)*r^2
    let w := r^3
    jAt u r * w^2 = k^3-3*k^2*w+27*k*w^2-9*w^3 := by
  dsimp only [jAt]
  ring

private theorem recover_cube {k w t a : ℚ}
    (hk : 3*w < k) (hw : 0 < w) (ht : 0 < t)
    (h₁ : a*w^2=k^3-3*k^2*w+27*k*w^2-9*w^3)
    (h₂ : a*t^2=k^3-3*k^2*t+27*k*t^2-9*t^3) :
    w = t := by
  have h : 0 < k-3*w := by linarith
  have hk' : 0 < k := by linarith
  apply mul_left_cancel₀ (show k^2*(k*w+(k-3*w)*t)+9*w^2*t^2 ≠ 0 by positivity)
  linear_combination t^2*h₁ - w^2*h₂

theorem recover_pair {u r v s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (hu : 2*r < u) (hj : jAt u r = jAt v s) (hh : hAt u r = hAt v s) :
    r = s ∧ u = v := by
  have hk : (u+r)*r^2=(v+s)*s^2 := by
    unfold jAt at hj
    unfold hAt at hh
    linear_combination hj/36 + hh/36
  have h := jAt_change v s
  dsimp only at h
  rw [← hj,← hk] at h
  have hk' : 3*r^3 < (u+r)*r^2 := by
    have h₀ : 0 < (u-2*r)*r^2 := mul_pos (sub_pos.mpr hu) (by positivity)
    linarith
  have he : r^3 = s^3 := recover_cube hk' (by positivity) (by positivity) (jAt_change u r) h
  have e : r = s := (show Odd 3 by decide).pow_injective he
  subst s
  exact ⟨rfl,add_right_cancel (mul_right_cancel₀ (by positivity : r^2 ≠ 0) hk)⟩

noncomputable def discriminant (a b h j v : ℚ) : ℚ[X] :=
  (C a*X^2*C h-C b*hAt (C v) X)^2 -
  (C a*X^2-C b)*(C a*X^2*C j^2-C b*(jAt (C v) X)^2)

theorem collision_square {a b m u r v s : ℚ}
    (h : a*s^2*AGI.Density.M m (-u) r = b*AGI.Density.M m (-v) s) :
    IsSquare ((discriminant a b (hAt u r) (jAt u r) v).eval s) := by
  refine ⟨(a*s^2-b)*m+(a*s^2*hAt u r-b*hAt v s),?_⟩
  rw [richmond_quadratic,richmond_quadratic] at h
  unfold discriminant
  simp only [hAt,jAt,eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_add,eval_neg,
    eval_ofNat] at *
  linear_combination -(a*s^2-b)*h

theorem discriminant_degree (a b h j v : ℚ) :
    (discriminant a b h j v).natDegree ≤ 8 := by
  unfold discriminant jAt hAt
  compute_degree

theorem discriminant_top (a b h j v : ℚ) :
    (discriminant a b h j v).coeff 8 = 256*a*b := by
  have hu : ((C a*X^2*C h-C b*hAt (C v) X)^2).natDegree < 8 := by
    unfold hAt
    compute_degree; decide
  have hm : (C a*X^2-C b).natDegree ≤ 2 := by compute_degree
  have hv : (C a*X^2*C j^2-C b*(jAt (C v) X)^2).natDegree ≤ 6 := by
    unfold jAt
    compute_degree
  have ht : (jAt (C v) X).natDegree ≤ 3 := by unfold jAt; compute_degree
  have hz : ((jAt (C v) X)^2).coeff 6 = 16^2 := by
    have h₁ : ((jAt (C v) X)^2).coeff 6 = (jAt (C v) X).coeff 3 ^ 2 :=
      coeff_pow_of_natDegree_le ht
    rw [h₁]
    have hm' : ((C v)^3+24*C v*X^2).natDegree < 3 := by compute_degree; decide
    unfold jAt
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt hm']
    simp [coeff_X_pow]
  have hf : ((C a*X^2-C b)*(C a*X^2*C j^2-C b*(jAt (C v) X)^2)).coeff 8 =
      (C a*X^2-C b).coeff 2 * (C a*X^2*C j^2-C b*(jAt (C v) X)^2).coeff 6 :=
    coeff_mul_add_eq_of_natDegree_le hm hv
  have hn : (C a*X^2*C j^2).natDegree < 6 := by compute_degree; decide
  unfold discriminant
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hu,hf,coeff_sub,coeff_sub,
    coeff_eq_zero_of_natDegree_lt hn,coeff_C_mul,coeff_C_mul,hz]
  simp [coeff_X_pow]
  ring

theorem nonsquare_discriminant {a b h j v : ℚ} (hab : ¬ IsSquare (a*b)) :
    ¬ IsSquare (discriminant a b h j v) := by
  have h₀ : 256*a*b ≠ 0 := by
    intro he
    exact hab ⟨0,by linear_combination he/256⟩
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (discriminant_degree a b h j v)
    (by rw [discriminant_top]; exact h₀)
  have h₁ : (discriminant a b h j v).leadingCoeff = 256*a*b := by
    rw [leadingCoeff,hd,discriminant_top]
  rintro ⟨f,hf⟩
  rw [hf,leadingCoeff_mul] at h₁
  exact hab ⟨f.leadingCoeff/16,by linear_combination -h₁/256⟩

#print axioms richmond_quadratic
#print axioms richmond_lift
#print axioms recover_pair
#print axioms collision_square
#print axioms discriminant_degree
#print axioms discriminant_top
#print axioms nonsquare_discriminant
end ThreeCubesResearch.ICN.Reciprocal
