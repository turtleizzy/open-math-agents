import Dec29FXRigidCore

/-! Algebra of the affine component and the exact change of lattice bases. -/
namespace ThreeCubesResearch.FX.Affine
open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem graph_origin {h : ι → K} (tr : ∑ i, h i = 0) (nz : ∀ i, h i ≠ 0)
    (nr : ∀ i j k, h i - h j + h k ≠ 0)
    (f : Matrix ι ι K →ₗ[K] (ι → K))
    (lie : ∀ X Y : Matrix ι ι K, X.trace = 0 → Y.trace = 0 →
      f (X*Y-Y*X) = f X ᵥ* Y - f Y ᵥ* X) :
    ∃! w : ι → K, ∀ X : Matrix ι ι K, X.trace = 0 → f X + w ᵥ* X = 0 := by
  let H := diagonal h
  have hH : H.trace = 0 := (trace_diagonal h).trans tr
  let w : ι → K := fun i => -f H i / h i
  have fw : f H + w ᵥ* H = 0 := by
    ext i
    rw [Pi.add_apply,vecMul_diagonal]
    simp [w,nz]
  refine ⟨w,?_,?_⟩
  · intro X hX
    ext k
    let Y : Matrix ι ι K := Matrix.of (fun i j => X i j / (h i - h j + h k))
    have eq : X = H*Y - Y*H + h k • Y := by
      ext i j
      rw [Matrix.add_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,
        Matrix.smul_apply,smul_eq_mul]
      dsimp only [Y,Matrix.of_apply]
      field_simp [nr i j k]
    have hY : Y.trace = 0 := by
      have t := congrArg Matrix.trace eq
      rw [hX,trace_add,trace_sub,trace_mul_comm,sub_self,zero_add,trace_smul,smul_eq_mul] at t
      exact (mul_eq_zero.mp t.symm).resolve_left (nz k)
    rw [eq,map_add,map_smul,lie H Y hH hY,vecMul_add,vecMul_sub,vecMul_smul,
        ←vecMul_vecMul,←vecMul_vecMul]
    rw [show f H = -(w ᵥ* H) from (eq_neg_iff_add_eq_zero.mpr fw),neg_vecMul]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply,H,vecMul_diagonal]
    ring
  · intro u hu
    ext i
    have e := congrFun (hu H hH) i
    rw [Pi.add_apply,vecMul_diagonal,Pi.zero_apply] at e
    exact (eq_div_iff (nz i)).mpr (eq_neg_iff_add_eq_zero.mpr ((add_comm ..).trans e))

theorem graph_origin_three (f : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] (Fin 3 → ℚ))
    (lie : ∀ X Y : Matrix (Fin 3) (Fin 3) ℚ, X.trace = 0 → Y.trace = 0 →
      f (X*Y-Y*X) = f X ᵥ* Y - f Y ᵥ* X) :
    ∃! w : Fin 3 → ℚ, ∀ X : Matrix (Fin 3) (Fin 3) ℚ, X.trace = 0 → f X + w ᵥ* X = 0 := by
  apply graph_origin (h := ![1,3,-4]) _ _ _ f lie
  · norm_num [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

theorem orbit_change {B : Matrix ι ι K} (unit : IsUnit B.det)
    (B' G R D : Matrix ι ι K) (u t t' : ι → K) (c : K) :
    let A := c • (B' * B⁻¹)
    let b := c • ((t'-t) ᵥ* B⁻¹)
    A * (B * G * R * D) = B' * G * (c • (R * D)) ∧
    b ᵥ* (B * G * R * D) + c • (((t-u) ᵥ* (G*R)) ᵥ* D) =
      (t'-u) ᵥ* (G * (c • (R*D))) := by
  have e : B⁻¹ * (B * G * R * D) = G * (R*D) := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul B unit,
      Matrix.one_mul,Matrix.mul_assoc]
  dsimp only
  constructor
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,e,Matrix.mul_assoc]
  · rw [smul_vecMul,vecMul_vecMul,e,vecMul_vecMul,Matrix.mul_assoc G R D,
      ←smul_add,←add_vecMul,sub_add_sub_cancel,Matrix.mul_smul,vecMul_smul]

#print axioms graph_origin
#print axioms graph_origin_three
#print axioms orbit_change
end ThreeCubesResearch.FX.Affine
