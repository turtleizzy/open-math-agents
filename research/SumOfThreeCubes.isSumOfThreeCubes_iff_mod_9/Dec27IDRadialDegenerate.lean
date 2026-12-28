import Dec27IDRadialHessian

/-! A nonpositive Hessian discriminant forces proportionality
in the difference pencil. -/
namespace ThreeCubesResearch.ID.Radial.Plane
open CubicPath

variable {A B : Point ℤ} {n m l r s : ℤ}

theorem proportional (hn : n≠0) (hd : A 3≠0)
    (ha : On n A) (ht : mix n A B=0)
    (h0 : u A B=0) (h1 : v A B=0) (h2 : w A B=0) :
    ∀ j, A 3*B j=B 3*A j := by
  unfold u at h0
  unfold v at h1
  unfold w at h2
  unfold On at ha
  unfold mix at ht
  intro j
  apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero 2 hd))
  fin_cases j
  · change n*A 3^2*(A 3*B 0) = n*A 3^2*(B 3*A 0)
    linear_combination -B 0*ha+A 0*ht-A 1^2*h2+A 2^2*h1
  · change n*A 3^2*(A 3*B 1) = n*A 3^2*(B 3*A 1)
    linear_combination -B 1*ha+A 1*ht+A 0^2*h2-A 2^2*h0
  · change n*A 3^2*(A 3*B 2) = n*A 3^2*(B 3*A 2)
    linear_combination -B 2*ha+A 2*ht-A 0^2*h1+A 1^2*h0
  · change n*A 3^2*(A 3*B 3) = n*A 3^2*(B 3*A 3)
    ring

theorem degenerate (hn : n≠0) (hd : A 3≠0) (he : B 3≠0)
    (ha : On n A) (hb : On n B) (ht : mix n A B=0)
    (hr : Rate n m l A B) (hl : l≠0) (hrs : IsCoprime r s) (hi : In r s A) (hj : In r s B)
    (h : (m-l)^2*l*(4*m+5*l) ≤ 0) : m=l ∧ ∀ j, A 3*B j=B 3*A j := by
  have hh := polar ha hb ht hr hrs hi hj
  have hu : 4*(u A B)^6+(w A B)^6 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0<l^4 by positivity)
    rw [hh,mul_assoc _ l,mul_assoc]
    have hs : 0 ≤ n^4*A 3^6*B 3^6 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hs (by rw [←mul_assoc]; exact h)
  have h0 : u A B=0 := by
    by_contra e
    have : 0<(u A B)^6 := by positivity
    nlinarith [show 0≤(w A B)^6 by positivity]
  have h1 : v A B=0 := by rw [first_pair hrs hi hj,h0,neg_zero]
  have h2 : w A B=0 := by
    by_contra e
    have : 0<(w A B)^6 := by positivity
    simp [h0] at hu
    omega
  have hp := proportional hn hd ha ht h0 h1 h2
  refine ⟨?_,hp⟩
  have h' : B 3*mix n B A=0 := by
    unfold mix
    unfold On at hb
    linear_combination A 3*hb-B 0^2*hp 0-B 1^2*hp 1-B 2^2*hp 2
  have h'' := (mul_eq_zero.mp h').resolve_left he
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 he)) hd)
  unfold Rate at hr
  linear_combination l*h''-hr

theorem exceptional (hn : n≠0) (hd : A 3≠0) (he : B 3≠0)
    (ha : On n A) (hb : On n B) (ht : mix n A B=0)
    (hr : Rate n m l A B) (hl : l≠0) (hrs : IsCoprime r s) (hi : In r s A) (hj : In r s B)
    (h : Exceptional m l) : m=l ∨ m= -l := by
  rcases h with h|h|h|h
  · exact .inl h
  · exact .inr h
  · exact .inl (degenerate hn hd he ha hb ht hr hl hrs hi hj (by
      rw [h]
      rw [show (-2*l-l)^2*l*(4*(-2*l)+5*l)=(l^2)^2*(-27) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by decide))).1
  · exact .inl (degenerate hn hd he ha hb ht hr hl hrs hi hj (by
      rw [show 4*m+5*l=0 by omega,mul_zero])).1

#print axioms degenerate
#print axioms exceptional

end ThreeCubesResearch.ID.Radial.Plane
