import Mathlib

/-! Real factorization of a cubic with positive discriminant, in a form giving its three elementary symmetric functions. -/
namespace ThreeCubesResearch.Form

def discr {R : Type*} [CommRing R] (e b c h : R) :=
  b^2*c^2-4*e*c^3+4*b^3*h-27*e^2*h^2-18*e*b*c*h

theorem real_root (a b c : ℝ) : ∃ v : ℝ, v^3+a*v^2+b*v+c=0 := by
  let t := 1+|a| +|b| +|c|
  have u : 1≤ t := by unfold t;linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have v : 0≤ t := by linarith
  have w : t≤ t^2 := by nlinarith
  have r : |a| *t^2+|b| *t+|c| ≤ t^3 := by
    have m : (1+|a| +|b| +|c|)*t^2=t^3 := by change t*t^2=_;ring
    linarith [mul_le_mul_of_nonneg_left w (abs_nonneg b),
      mul_le_mul_of_nonneg_left (u.trans w) (abs_nonneg c),sq_nonneg t]
  let f (x : ℝ) := x^3+a*x^2+b*x+c
  have h : Continuous f := by unfold f;fun_prop
  have l : f (-t)≤0 := by
    unfold f
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg t),
      mul_le_mul_of_nonneg_right (neg_le_abs b) v,le_abs_self c]
  have k : 0≤ f t := by
    unfold f
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs a) (sq_nonneg t),
      mul_le_mul_of_nonneg_right (neg_le_abs b) v,neg_le_abs c]
  obtain ⟨x,_,d⟩ := intermediate_value_Icc (neg_le_self v) h.continuousOn (show (0:ℝ)∈Set.Icc (f (-t)) (f t) from ⟨l,k⟩)
  exact ⟨x,d⟩

theorem roots {e b c h : ℝ} (ne : e≠0) (hd : 0< discr e b c h) :
    ∃ r s t : ℝ, b= -e*(r+s+t) ∧ c=e*(r*s+r*t+s*t) ∧ h=e*r*s*t := by
  obtain ⟨r,d⟩ := real_root (b/e) (c/e) (-h/e)
  field_simp at d
  have f : h=e*r^3+b*r^2+c*r := by linarith
  let u := b+e*r
  let v := c+b*r+e*r^2
  have g : discr e b c h=(u^2-4*e*v)*(3*e*r^2+2*b*r+c)^2 := by
    rw [f]
    unfold discr u v
    ring
  have w : 0≤ u^2-4*e*v := by
    rw [g] at hd
    exact (pos_of_mul_pos_left hd (sq_nonneg _)).le
  let z := Real.sqrt (u^2-4*e*v)
  have hz : z^2=u^2-4*e*v := Real.sq_sqrt w
  unfold u v at hz
  refine ⟨r,(-u+z)/(2*e),(-u-z)/(2*e),?_,?_,?_⟩
  · unfold u;field_simp;ring
  · unfold u;field_simp;linear_combination hz
  · unfold u;field_simp;linear_combination r*hz+4*e*f

#print axioms roots

end ThreeCubesResearch.Form
