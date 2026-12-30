import Dec29FXDerivativeLattice

/-! Reduction of the congruence of differentials at the projective
difference chart, and removal of the common derivative factor in the
two-variable chart. -/
namespace ThreeCubesResearch.FX.Derivative

section Difference

open Finset

variable {K : Type*} [Field K] [Fintype K] {k d : ℕ}
abbrev Rows (K : Type*) (k d : ℕ) := Fin k → Fin d → K

/-- At most the reference row and one scalar can vary when the
differences of all rows belong to a fixed line. -/
theorem difference_bound (i : Fin k) (b : Rows K k d)
    (W : Finset (Rows K k d))
    (h : ∀ w ∈ W, ∃ c : K, ∀ j t, w j t - w i t = b j t * c) :
    W.card ≤ Fintype.card K ^ (d + 1) := by
  let f : ((Fin d → K) × K) → Rows K k d := fun r j t => r.1 t + b j t * r.2
  have H : Set.SurjOn f ↑(univ : Finset ((Fin d → K) × K)) ↑W := by
    intro w hw
    obtain ⟨c,hc⟩ := h _ hw
    refine ⟨(w i,c),mem_univ _,?_⟩
    funext j t
    change w i t + b j t * c = w j t
    rw [← hc j t]
    ring
  have h' := card_le_card_of_surjOn f H
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,pow_succ] using h'

end Difference

variable {m j A t g b Jt Jy h u Q x y z : ℤ}

/-- The cleared differential of m^e J(j/m,A/m) after removing
a multiple of J and multiplying by a unit. Here Jy=h*u. -/
theorem differential_cancel (hh : h ≠ 0)
    (hm : IsCoprime (h*Q) m) (hu : IsCoprime Q u)
    (hy : Jy = h*u) (hJ : h*Q ∣ Jt+b*Jy)
    (hj : h*Q ∣ j-m*t) (ha : h*Q ∣ A-m*g)
    (hf : h*Q ∣ Jt*(m*y-j*x)+Jy*(m*z-A*x)) :
    Q ∣ z-(g-t*b)*x-b*y := by
  have h₁ : h*Q ∣ m*(Jy*(z-(g-t*b)*x-b*y)) := by
    convert dvd_add
      (dvd_sub hf (dvd_mul_of_dvd_left hJ (m*y-j*x)))
      (dvd_mul_of_dvd_right
        (dvd_sub ha (dvd_mul_of_dvd_right hj b)) (Jy*x)) using 1 <;> try rfl
    ring
  have h₂ := hm.dvd_of_dvd_mul_left h₁
  rw [hy,mul_assoc] at h₂
  exact hu.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hh).mp h₂)

/-- The expression used for the character at a basis row depends
only on the smaller-precision parent when the second derivative
remainder is a multiple of its squared modulus. -/
theorem character_independent {D t' g' b' : ℤ}
    (hj : D ∣ j-m*t) (ht : D ∣ t'-t)
    (hg : D^2 ∣ g'-g-(t'-t)*b) (hb : D ∣ b'-b) :
    D^2 ∣ (m*g'+(j-m*t')*b')-(m*g+(j-m*t)*b) := by
  have hj' : D ∣ j-m*t' := by
    convert dvd_sub hj (dvd_mul_of_dvd_right ht m) using 1 <;> try rfl
    ring
  have hp := mul_dvd_mul hj' hb
  rw [←sq] at hp
  convert dvd_add (dvd_mul_of_dvd_right hg m) hp using 1 <;> try rfl
  ring

#print axioms difference_bound
#print axioms differential_cancel
#print axioms character_independent

end ThreeCubesResearch.FX.Derivative
