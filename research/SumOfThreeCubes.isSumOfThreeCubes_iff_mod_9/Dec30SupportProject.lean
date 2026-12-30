import Dec30SupportCut

/-! Projection and nonvanishing with a bounded loss at both active primes. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X : Vec} {G L m j t : ℤ}

/-- The same projection as for unit differences, using just the divisibility conclusion. -/
theorem Cut.project (h : Cut D A X B) (p : 0< B) : Projection A X B := by
  let W := A-D • X
  let α := W 1*slope A X 1+W 2*slope A X 2
  have e : α=A 0^2*polar W X := by
    have q : polar W A=0 := h.onPlane
    unfold α RootBarrier.slope polar
    unfold polar at q
    linear_combination -(X 0)^2*q
  have a (t : ℤ) (l : (B:ℤ)∣t*α) : (B:ℤ)∣t*coeff A 0 := by
    rw [e,←mul_assoc] at l
    exact h.cut l
  obtain ⟨v,u,d⟩ := dual (by positivity) a
  refine ⟨h.noncube,?_,?_⟩
  · intro t l r
    apply a
    unfold α
    rw [mul_add,mul_left_comm t (W 1),mul_left_comm t (W 2)]
    exact dvd_add (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right r _)
  intro m j s
  obtain ⟨r,f⟩ := s
  let t := v*(m*W 1+j*W 2)
  refine ⟨t*X 0^2,t,⟨m*u+v*W 2*r,?_⟩,⟨j*u-v*W 1*r,?_⟩,by simp⟩
  · unfold α at d
    unfold t
    linear_combination m*d+v*W 2*f
  · unfold α at d
    unfold t
    linear_combination j*d-v*W 1*f

theorem Cut.nonzero (h : Cut D A W B) (p : 0< G) (nz : m≠0 ∨ j≠0)
    (e : (B:ℤ)∣coeff A 0*m-t*slope A W 1) (u : (B:ℤ)∣coeff A 0*j-t*slope A W 2)
    (a : G*|m|≤ L) (b : G*|j|≤ L) (s : |coeff A 0|^2*L<(B:ℤ)) :
    ¬(B:ℤ)∣G*t*A 0^2*polar (A-D • W) W := by
  intro bad
  have d := h.cut bad
  let C := coeff A 0
  have one (x y : ℤ) (f : (B:ℤ)∣C*x-t*y) (l : G*|x|≤ L) (z : x≠0) : False := by
    have v : (B:ℤ)∣C^2*(G*x) := by
      rw [show C^2*(G*x)=G*C*(C*x-t*y)+(G*t*C)*y by ring]
      exact dvd_add (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_left d _)
    have k := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (pow_ne_zero 2 h.noncube)
      (mul_ne_zero p.ne' z))) ((dvd_abs _ _).mpr v)
    rw [abs_mul,abs_pow,abs_mul,abs_of_pos p] at k
    exact s.not_ge (k.trans (mul_le_mul_of_nonneg_left l (by positivity)))
  exact nz.elim (one _ _ e a) (one _ _ u b)

#print axioms Cut.project
#print axioms Cut.nonzero

end ThreeCubesResearch.Support
