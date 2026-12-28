import Dec28XSExceptions

/-! Consolidating each omitted level into the preceding dyadic update. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ℕ} {M j : ℕ}
    {c : ℕ → ι} {f : ι → ℤ} {x y z : Digits}

def omitted (S : Set ℕ) (M : ℕ) := {j : ℕ | M≤j ∧ j+1∈S}

noncomputable def before (S : Set ℕ) (x : Digits) (j : ℕ) : ℤ := by
  classical
  exact if j∈S then x.val (j+1) else x.val j

noncomputable def jump (S : Set ℕ) (x : Digits) (j : ℕ) : ℤ := by
  classical
  exact (if j∈S then 0 else x.step j) + 2*x.step (j+1)

theorem jump_bound (S : Set ℕ) (x : Digits) (j : ℕ) : |jump S x j| ≤ 6 := by
  obtain ⟨a,b⟩ := abs_le.mp (x.short j)
  obtain ⟨p,q⟩ := abs_le.mp (x.short (j+1))
  rw [abs_le,jump]
  split <;> omega

noncomputable def keep (S : Set ℕ) (M : ℕ) (x : Digits) (j : ℕ) : ℤ := by
  classical
  exact if M≤j ∧ j∉S ∧ j+1∉S then x.step j else 0

noncomputable def regular (S : Set ℕ) (M : ℕ) (x : Digits) : Digits where
  val j := ∑ k∈range j, 2^k * keep S M x k
  step := keep S M x
  short j := by
    unfold keep
    split
    · exact x.short _
    · decide
  next j := sum_range_succ _ _

theorem regular_zero (S : Set ℕ) (M : ℕ) (x : Digits) :
    (regular S M x).val 0=0 := by simp [regular]

theorem regular_start (S : Set ℕ) (M : ℕ) (x : Digits) :
    (regular S M x).val M=0 := by
  dsimp only [regular]
  apply sum_eq_zero
  intro i hi
  have h := mem_range.mp hi
  simp [keep,not_le.mpr h]

theorem regular_tangent
    (tg : ∀ j ≥ M, j∉S → j+1∉S →
      (x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2=0)
    (j : ℕ) :
    ((regular S M x).step j:ℤ_[2])*x.lim^2+
    (regular S M y).step j*y.lim^2+(regular S M z).step j*z.lim^2=0 := by
  simp only [regular,keep]
  split
  · rename_i e
    exact tg j e.1 e.2.1 e.2.2
  · simp

theorem grouped_update (x : Digits) (S : Set ℕ) (hj : M≤j) :
    before S x (j+1) = before S x j + 2^j*(regular S M x).step j +
      2^j*(if j∈omitted S M then jump S x j else 0) := by
  classical
  by_cases a : j∈S <;> by_cases b : j+1∈S <;>
    simp only [before,regular,keep,omitted,Set.mem_ofPred_eq,jump,hj,a,b,
      if_true,if_false,not_true_eq_false,not_false_eq_true,and_true,and_false] <;>
    rw [x.next] <;> try rw [x.next]
  all_goals ring

theorem weighted_next (S : Set ℕ) (c : ℕ → ι) (f : ι → ℤ) (j : ℕ) :
    (∑ i, f i * (series S c i).val (j+1)) =
    (∑ i, f i * (series S c i).val j) + 2^j*(if j∈S then f (c j) else 0) := by
  classical
  simp only [Digits.next,mul_add,sum_add_distrib]
  congr 1
  by_cases a : j∈S
  · rw [sum_eq_single_of_mem (c j) (mem_univ _)]
    · simp [series,a,mul_comm]
    · intro i _ ne
      simp [series,ne.symm]
  · simp [series,a]

theorem grouped_sum (fc : ∀ i ∈ omitted S M, f (c i)=jump S x i) (hj : M≤j) :
    before S x j = before S x M+
      (∑ i, f i*(series (omitted S M) c i).val j)+(regular S M x).val j := by
  classical
  induction j,hj using Nat.le_induction with
  | base =>
    have e : slice (omitted S M) M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨p,h⟩ := slice_mem.mp hk
      exact (not_le.mpr p) h.1
    rw [regular_start]
    simp [series,e,block]
  | succ j hj ih =>
    rw [grouped_update x S hj,weighted_next,Digits.next,ih]
    by_cases h : j∈omitted S M
    · rw [if_pos h,if_pos h,fc j h]
      ring
    · rw [if_neg h,if_neg h]
      ring

#print axioms grouped_sum
end ThreeCubesResearch.XS.Sparse
