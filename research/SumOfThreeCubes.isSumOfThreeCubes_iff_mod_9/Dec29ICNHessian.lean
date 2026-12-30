import Dec29ICNHessianReal

/-! Removal of the pivot hypothesis in the integral Hessian descent. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix Polynomial

set_option maxHeartbeats 310000

private theorem nonzero_on_curve (L : M ℝ) (hd : |L.det|=1) :
    ∃ t : ℤ, prod3 (L *ᵥ lift ![1,t,t^2]) ≠ 0 := by
  let q : I → ℝ[X] := fun i => C (L i 0)+C (L i 1)*X + C (L i 2)*X^2
  have hn (i : I) : q i ≠ 0 := by
    intro h
    have hr (j : I) : L i j = 0 := by
      have he : (q i).coeff j.val = L i j := by
        simp only [q,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
        fin_cases j <;> norm_num
        rfl
      rw [← he,h,coeff_zero]
    have hdet : L.det = 0 := by
      fin_cases i <;> simp [det_fin_three] at hr ⊢ <;> simp [hr]
    rw [hdet] at hd
    norm_num at hd
  by_contra! he
  apply mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Int.cast_injective (α:=ℝ))).mono ?_
  rintro _ ⟨t,rfl⟩
  simpa [q,prod3,Matrix.mulVec,vec3_dotProduct,lift] using he t

/-- A real volume-one splitting of the determinant cubic, evaluated on integer
vectors, forces an integral unimodular diagonalization of the original cubic. -/
theorem descent {T : I → M ℤ} (ht : Symmetric T) (L : M ℝ)
    (hd : |L.det|=1)
    (hh : ∀ v : V ℤ, prod3 (L *ᵥ lift v)=((combine T v).det:ℝ)) :
    ∃ R : M ℤ, IsUnit R.det ∧ ∀ x : V ℤ, eval T x =
      (R *ᵥ x) 0 ^ 3 + (R *ᵥ x) 1 ^ 3 + (R *ᵥ x) 2 ^ 3 := by
  obtain ⟨t,ht'⟩ := nonzero_on_curve L hd
  let P : M ℤ := !![1,0,0;t,1,0;t^2,0,1]
  let Q : M ℝ := !![1,0,0;t,1,0;t^2,0,1]
  have hp : P.det = 1 := by simp [P,det_fin_three]
  have hq : Q.det = 1 := by simp [Q,det_fin_three]
  have hP : IsUnit P.det := by rw [hp]; exact isUnit_one
  have he (v : V ℤ) : Q *ᵥ lift v = lift (P *ᵥ v) := by
    ext i
    fin_cases i <;> simp [P,Q,lift,Matrix.mulVec] <;> rfl
  have h₁ : |(L*Q).det|=1 := by rw [Matrix.det_mul,hq,mul_one,hd]
  have h₂ : (pullback T P 0).det ≠ 0 := by
    rw [hh] at ht'
    rw [pullback,Matrix.det_mul,Matrix.det_mul,det_transpose,hp,one_mul,mul_one]
    have hc : P.col 0 = ![1,t,t^2] := by ext i; fin_cases i <;> rfl
    rw [hc]
    exact_mod_cast ht'
  have h₃ (v : V ℤ) :
      prod3 ((L*Q) *ᵥ lift v)=((combine (pullback T P) v).det:ℝ) := by
    rw [← Matrix.mulVec_mulVec,he,hh,pull_combine,Matrix.det_mul,Matrix.det_mul,
       det_transpose,hp,one_mul,mul_one]
  obtain ⟨D,hu,h⟩ := real_descent (pull_symm ht P) (L*Q) h₁ h₂ h₃
  have hi := congrArg Matrix.det (Matrix.mul_nonsing_inv P hP)
  rw [Matrix.det_mul,hp,one_mul,det_one] at hi
  refine ⟨D * P⁻¹,by rw [Matrix.det_mul,hi,mul_one]; exact hu,?_⟩
  intro x
  have h' := h (P⁻¹ *ᵥ x)
  rw [pull_eval] at h'
  simpa [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv P hP] using h'

theorem first_entry {T : I → M ℤ} (ht : Symmetric T) (L : M ℝ)
    (hd : |L.det|=1)
    (hh : ∀ v : V ℤ, prod3 (L *ᵥ lift v)=((combine T v).det:ℝ)) :
    ∃ x y z : ℤ, x^3+y^3+z^3 = T 0 0 0 := by
  obtain ⟨R,_,he⟩ := descent ht L hd hh
  refine ⟨(R *ᵥ e 0) 0,(R *ᵥ e 0) 1,(R *ᵥ e 0) 2,?_⟩
  rw [← he]
  simp [eval,e,combine]

#print axioms descent
#print axioms first_entry
end ThreeCubesResearch.ICN.Hessian
