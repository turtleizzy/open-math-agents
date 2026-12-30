import Dec30NXCommonSparse

/-! Uniform integral lifts of common rows for every finite family of bounded-width product coefficients. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {n m : ℤ} {ι : Type*} [Fintype ι] {d e : ℕ → ℕ} {a : ι → ℕ → ℕ}

def column (a : ι → ℕ → ℕ) (e : ℕ → ℕ) (r : ℕ) (i : ι) : ℤ :=
  ∏ j ∈ Finset.range r, (a i j:ℤ)^(e j)

theorem grid_positive (nz : n≠0) (ad : Positive n) (q : ∀ j, scale n d j∣e j)
    (f : ∀ i j, Eligible n (a i j)) (v : ∀ j, width (fun i => a i j) ≤ d j)
    (r : ℕ) (hm : m≠0) : Rows n m (column a e r) := by
  classical
  choose X h t using fun i j => eligible_factor n _ (f i j)
  have l (j : ℕ) : width (fun i => (X i j).norm)≤d j := by
    simp_rw [t]
    exact (width_comp (fun i => a i j) (fun x => (x:ℤ))).trans (v _)
  have g (i : ι) : Clean n (partialProduct X e r i) :=
    Clean.prod _ (fun j => (h i j).pow _)
  have b : (fun i => (partialProduct X e r i).norm)=column a e r := by
    funext i
    simp [column,partialProduct,map_prod,t]
  rw [←b]
  exact finite_rows ad nz g (sparse_product nz l q r) hm

theorem signed_rows (nz : n≠0) (ad : n%9≠4 ∧ n%9≠5) :
    ∃ σ : ℤ, (σ=1 ∨ σ= -1) ∧ ∀ d e : ℕ → ℕ, (∀ j, scale n d j∣e j) →
    ∀ ι : Type, [Fintype ι] → ∀ a : ι → ℕ → ℕ, (∀ i j, Eligible n (a i j)) →
      (∀ j, width (fun i => a i j) ≤ d j) → ∀ r : ℕ, ∀ m : ℤ, m≠0 →
        Rows n m (fun i => σ*column a e r i) := by
  by_cases w : Positive n
  · refine ⟨1,.inl rfl,fun d e q ι _ a f v r m hm => ?_⟩
    simpa using grid_positive nz w q f v r hm
  have j : Positive (-n) := by unfold Positive at *;omega
  refine ⟨-1,.inr rfl,fun d e q ι _ a f v r m hm L => ?_⟩
  have q' : ∀ i, scale (-n) d i∣e i := by rw [scale_neg];exact q
  obtain ⟨z,h,g⟩ := grid_positive (neg_ne_zero.mpr nz) j q'
    (fun i k => (f i k).neg) v r hm L
  refine ⟨-z,by simpa using h,fun i => ?_⟩
  obtain ⟨X,c,y⟩ := g i
  exact ⟨X,c,by linear_combination -y⟩

#print axioms signed_rows

end Common

end ThreeCubesResearch.NX
