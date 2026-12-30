import Dec30LadderSize
import Dec30LadderKernel
import Dec30LadderPoly

/-! A rational graph of bounded degree through all the short lifts at a scale. -/
namespace ThreeCubesResearch.Ladder

open Polynomial Matrix

structure Curve (t : ℕ) where
  P : ℚ[X]
  Q : ℚ[X]
  left : P.natDegree≤ t
  right : Q.natDegree≤ t
  nonzero : P≠0 ∨ Q≠0

variable {t : ℕ} {d : Sample}

theorem relation (p : 0< t) (n : d.x≠0) (v : Index t → ℚ)
    (s : (fun j => (row t d j:ℚ)) ⬝ᵥ v=0) :
    Fits (build (fun i : Fin (t+1) => v (.inl i)))
      (build (fun i : Fin t => v (.inr i))) d := by
  rw [dotProduct,Fintype.sum_sum_type] at s
  simp only [row] at s
  let u := fun i : Fin (t+1) => v (.inl i)
  let w := fun i : Fin t => v (.inr i)
  rw [build_term d.x d.y d.g n u (le_refl (t+1)),
    build_term (t:=t-1) d.x d.y d.k n w (by omega)] at s
  have nz : (d.x:ℚ)≠0 := by exact_mod_cast n
  rw [show (d.x:ℚ)^t=(d.x:ℚ)^(t-1)*d.x by rw [←pow_succ,Nat.sub_add_cancel p]] at s
  unfold Fits dir
  apply mul_left_cancel₀ (pow_ne_zero (t-1) nz)
  unfold u w at s
  linear_combination s

theorem polynomial_pair (p : 0< t) {α : Type} (f : α → Sample) (n : ∀ i, (f i).x≠0)
    (v : Index t → ℚ) (ne : v≠0) (h : ∀ i, (fun j => (row t (f i) j:ℚ)) ⬝ᵥ v=0) :
    ∃ R : Curve t, ∀ i, Fits R.P R.Q (f i) := by
  let u := fun i : Fin (t+1) => v (.inl i)
  let w := fun i : Fin t => v (.inr i)
  refine ⟨⟨build u,build w,build_degree u le_rfl,build_degree w (by omega),?_⟩,
    fun i => relation p (n i) v (h i)⟩
  by_contra bad
  push Not at bad
  apply ne
  funext j
  cases j with
  | inl j =>
    change u j=0
    rw [←build_coeff u j,bad.1,coeff_zero]
  | inr j =>
    change w j=0
    rw [←build_coeff w j,bad.2,coeff_zero]

theorem interpolate {b X : ℕ} (p : 0< b) (z : (order b+1+order b).factorial< X)
    {r s C : ℤ} (c : C≠0) {α : Type} (f : α → Sample) (n : ∀ i, (f i).x≠0)
    (u : ∀ i, Along ((X:ℤ)^(depth b)) r s (scaled C (f i)))
    (v : ∀ i, Small b X (scaled C (f i))) :
    ∃ R : Curve (order b), ∀ i, Fits R.P R.Q (f i) := by
  have pt : 0< order b := by have := scales p;omega
  obtain ⟨w,wne,ww⟩ := common_kernel (fun i => row (order b) (scaled C (f i)))
    (fun a => det_zero p z (fun i => scaled C (f (a i))) (fun i => u _) (fun i => v _))
  obtain ⟨w',wn,h⟩ := unscale c wne (f:=f) ww
  exact polynomial_pair pt f n w' wn h

#print axioms interpolate

end ThreeCubesResearch.Ladder
