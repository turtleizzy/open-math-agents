import Dec29ICNHessianParity

/-! Exact recovery from the normalized split Hessian. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

set_option maxHeartbeats 1800000

def combine (T : I → M ℤ) (x : V ℤ) : M ℤ :=
  x 0 • T 0 + x 1 • T 1 + x 2 • T 2

def e (i : I) : V ℤ := Pi.single i 1

private theorem combine_pair (T : I → M ℤ) (i j : I) (k : ℤ) :
    combine T (e i+k • e j) = T i + k • T j := by
  have h : ∀ l, combine T (e l) = T l := by
    intro l
    fin_cases l <;> simp [combine,e]
  conv_rhs => rw [← h i,← h j]
  simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,smul_add]
  abel

private theorem det_pair {T : I → M ℤ} (hn : Normalized T) (i j : I) (k : ℤ) :
    (T i + k • T j).det=0 := by
  rw [← combine_pair]
  unfold combine
  rw [hn]
  fin_cases i <;> fin_cases j <;> simp [e]

private theorem det_single {T : I → M ℤ} (hn : Normalized T) (i : I) :
    (T i).det=0 := by simpa using det_pair hn i i 0

theorem adj_zero {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T) (i : I) :
    (T i).adjugate=0 := by
  let A := (T i).adjugate
  have hs : Aᵀ=A := by
    unfold A
    rw [adjugate_transpose]
    congr 1
    ext j k
    exact ht.symm i k j
  have hz : ∀ j, (fun k => A k j) = 0 := by
    intro j
    apply no_null ht hn
    intro l
    have h : A * T l * A=0 :=
      squeeze_adj (T i) (T l) (det_single hn i) (det_single hn l)
        (by simpa using det_pair hn i l 1)
        (by simpa [sub_eq_add_neg] using det_pair hn i l (-1))
    calc
      _ = (A * T l * A) j j := by
        rw [mul_assoc,Matrix.mul_apply]
        unfold quad dotProduct
        apply Finset.sum_congr rfl
        intro k _
        have he : A k j = A j k := congrArg (fun R : M ℤ => R j k) hs
        rw [← he]
        rfl
      _ = 0 := by rw [h]; rfl
  ext j k
  exact congrFun (hz k) j

private def P (T : I → M ℤ) (i : I) :=
  (T 0+T 1+T 2).adjugate * T i

private theorem total_det {T : I → M ℤ} (hn : Normalized T) :
    (T 0 + T 1 + T 2).det=1 := by simpa using hn 1 1 1

private theorem p_sum {T : I → M ℤ} (hn : Normalized T) :
    P T 0 + P T 1 + P T 2=1 := by
  unfold P
  rw [← mul_add,← mul_add,adjugate_mul,total_det hn,one_smul]

private theorem p_idem {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T) (i : I) :
    P T i * P T i = P T i := by
  apply projection
  · unfold P
    rw [adjugate_mul_distrib,adj_zero ht hn,zero_mul]
  · unfold P
    rw [Matrix.det_mul,det_single hn,mul_zero]
  · obtain ⟨j,k,h⟩ : ∃ j k : I, 1-P T i = P T j + P T k := by
      have hs := p_sum hn
      have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
      rcases hi with rfl|rfl|rfl
      · exact ⟨1,2,by rw [← hs]; abel⟩
      · exact ⟨0,2,by rw [← hs]; abel⟩
      · exact ⟨0,1,by rw [← hs]; abel⟩
    rw [h]
    unfold P
    rw [← mul_add, Matrix.det_mul,show (T j+T k).det=0 by simpa using det_pair hn j k 1,mul_zero]

private theorem p_orth {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T)
    {i j : I} (hij : i ≠ j) : P T i * P T j=0 := by
  obtain ⟨k,hk⟩ : ∃ k : I, P T i + P T j + P T k = 1 := by
    have h := p_sum hn
    have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    have hj : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
    · contradiction
    · exact ⟨2,h⟩
    · exact ⟨1,by rw [← h]; abel⟩
    · exact ⟨2,by rw [← h]; abel⟩
    · contradiction
    · exact ⟨0,by rw [← h]; abel⟩
    · exact ⟨1,by rw [← h]; abel⟩
    · exact ⟨0,by rw [← h]; abel⟩
    · contradiction
  exact orthogonal _ _ _ (p_idem ht hn i) (p_idem ht hn j) (p_idem ht hn k) hk

theorem mixed_zero {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T)
    {i j : I} (hij : i ≠ j) : (T i).col j=0 := by
  have he : T i *ᵥ e j = T j *ᵥ e i := by
    simp only [e,mulVec_single_one]
    ext k
    exact (ht.symm _ _ _).trans ((ht.swap _ _ _).trans (ht.symm _ _ _))
  have hp : P T i *ᵥ e j = P T j *ᵥ e i := by
    unfold P
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]
  have hz : P T i *ᵥ e j=0 := by
    calc
      _ = P T i *ᵥ (P T i *ᵥ e j) := by rw [Matrix.mulVec_mulVec,p_idem ht hn]
      _ = 0 := by rw [hp,Matrix.mulVec_mulVec,p_orth ht hn hij,zero_mulVec]
  have h := congrArg (fun w : V ℤ => (T 0+T 1+T 2) *ᵥ w) hz
  change (T 0+T 1+T 2) *ᵥ (P T i *ᵥ e j)=(T 0+T 1+T 2) *ᵥ 0 at h
  rw [Matrix.mulVec_mulVec] at h
  simpa [P,← mul_assoc,mul_adjugate,total_det hn,e] using h

#print axioms adj_zero
#print axioms mixed_zero
end ThreeCubesResearch.ICN.Hessian
