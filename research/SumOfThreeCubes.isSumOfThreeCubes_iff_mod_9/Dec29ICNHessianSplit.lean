import Dec29ICNHessianNormalized

/-! An integral unimodular splitting of the determinant polynomial recovers a signed diagonal cubic. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

set_option maxHeartbeats 1500000

def eval (T : I → M ℤ) (x : V ℤ) : ℤ := x ⬝ᵥ (combine T x *ᵥ x)
def pullback (T : I → M ℤ) (L : M ℤ) (i : I) : M ℤ :=
  Lᵀ * combine T (L.col i) * L

private theorem commutes {T : I → M ℤ} (ht : Symmetric T) (x y : V ℤ) :
    combine T x *ᵥ y = combine T y *ᵥ x := by
  ext i
  have h (j k : I) : T j i k = T k i j :=
    (ht.symm _ _ _).trans ((ht.swap _ _ _).trans (ht.symm _ _ _))
  simp only [combine,Matrix.mulVec,vec3_dotProduct,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,h 1 0,h 2 0,h 2 1]
  ring

theorem pull_symm {T : I → M ℤ} (ht : Symmetric T) (L : M ℤ) :
    Symmetric (pullback T L) := by
  have hs (i : I) : (pullback T L i)ᵀ=pullback T L i := by
    have h : ∀ j, (T j)ᵀ=T j := fun j => by ext k l; exact ht.symm j l k
    simp only [pullback,combine,Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_add,
      Matrix.transpose_transpose,h,mul_assoc]
  have hc (i j : I) : (pullback T L i).col j=(pullback T L j).col i := by
    rw [← Matrix.mulVec_single_one,← Matrix.mulVec_single_one]
    simp only [pullback,← Matrix.mulVec_mulVec]
    rw [mulVec_single_one,mulVec_single_one]
    rw [commutes ht (L.col i) (L.col j)]
  have he : ∀ i j k, pullback T L i j k = pullback T L i k j :=
    fun i j k => congrArg (fun a : M ℤ => a k j) (hs i)
  exact ⟨fun i j k => (he i j k).trans ((congrFun (hc i j) k).trans (he j k i)),he⟩

theorem pull_combine (T : I → M ℤ) (L : M ℤ) (x : V ℤ) :
    combine (pullback T L) x=Lᵀ * combine T (L *ᵥ x) * L := by
  ext i j
  simp only [combine,pullback,Matrix.mulVec,vec3_dotProduct,Matrix.mul_apply,
    Fin.sum_univ_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.col_apply]
  ring

theorem pull_eval (T : I → M ℤ) (L : M ℤ) (x : V ℤ) :
    eval (pullback T L) x=eval T (L *ᵥ x) := by
  unfold eval
  rw [pull_combine,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem diagonal_combine {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T) (x : V ℤ) :
    combine T x = diagonal fun i => x i * T i i i := by
  let d := fun i => T i i i
  have he (i j k : I) : T i j k = if i=j ∧ i=k then d i else 0 := by
    by_cases hik : i=k
    · by_cases hij : i=j
      · subst k; subst j; simp [d]
      · rw [if_neg (by simp [hij]),ht.symm]
        exact congrFun (mixed_zero ht hn hij) k
    · rw [if_neg (by simp [hik])]
      exact congrFun (mixed_zero ht hn hik) j
  change combine T x = diagonal fun i => x i * d i
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [combine,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply,
      he] <;> simp

theorem normalized_cubes {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T) :
    ∃ D : M ℤ, D.det=1 ∧ ∀ x : V ℤ, eval T x =
      (D *ᵥ x) 0 ^ 3 + (D *ᵥ x) 1 ^ 3 + (D *ᵥ x) 2 ^ 3 := by
  let d := fun i => T i i i
  have hd : d 0 * d 1 * d 2 = 1 := by
    have h : (combine T ![1,1,1]).det=1 := by simpa [combine] using hn 1 1 1
    rw [diagonal_combine ht hn,det_diagonal,Fin.prod_univ_three] at h
    simpa [d] using h
  have hd' : ∀ i, d i ^ 3 = d i := by
    have hh : IsUnit (d 0 * d 1 * d 2) := by rw [hd]; exact isUnit_one
    rw [IsUnit.mul_iff,IsUnit.mul_iff] at hh
    have hu : ∀ i, IsUnit (d i) := by
      intro i
      fin_cases i
      · exact hh.1.1
      · exact hh.1.2
      · exact hh.2
    intro i
    rcases Int.isUnit_iff.mp (hu i) with h|h <;> rw [h] <;> norm_num
  refine ⟨diagonal d,by rw [det_diagonal,Fin.prod_univ_three,hd],?_⟩
  intro x
  unfold eval
  rw [diagonal_combine ht hn]
  simp only [Matrix.mulVec_diagonal,vec3_dotProduct,mul_pow,hd']
  unfold d
  ring

theorem split_cubes {T : I → M ℤ} (ht : Symmetric T) (L : M ℤ)
    (hl : IsUnit L.det)
    (hh : ∀ x : V ℤ, (combine T x).det = (L *ᵥ x) 0 * (L *ᵥ x) 1 * (L *ᵥ x) 2) :
    ∃ R : M ℤ, IsUnit R.det ∧ ∀ x : V ℤ, eval T x =
      (R *ᵥ x) 0 ^ 3 + (R *ᵥ x) 1 ^ 3 + (R *ᵥ x) 2 ^ 3 := by
  have hn : Normalized (pullback T L⁻¹) := by
    intro a b c
    change (combine (pullback T L⁻¹) ![a,b,c]).det = _
    rw [pull_combine,Matrix.det_mul,Matrix.det_mul,det_transpose,hh]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv L hl,one_mulVec]
    have h : IsUnit (L⁻¹).det := by
      have hu := congrArg Matrix.det (Matrix.mul_nonsing_inv L hl)
      rw [Matrix.det_mul,det_one] at hu
      exact isUnit_of_mul_isUnit_right (show IsUnit (L.det * (L⁻¹).det) by rw [hu]; exact isUnit_one)
    rcases Int.isUnit_iff.mp h with e|e <;> simp [e]
  obtain ⟨D,hd,he⟩ := normalized_cubes (pull_symm ht L⁻¹) hn
  refine ⟨D * L,by rw [Matrix.det_mul,hd,one_mul]; exact hl,?_⟩
  intro x
  have h := he (L *ᵥ x)
  rw [pull_eval] at h
  simpa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul L hl] using h

#print axioms pull_symm
#print axioms pull_combine
#print axioms pull_eval
#print axioms diagonal_combine
#print axioms normalized_cubes
#print axioms split_cubes
end ThreeCubesResearch.ICN.Hessian
