import Dec30HAGridFlux

/-! A constant label on any face forces that face to have zero degree. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {S : Finset ℕ} {f : Data} {x y : Point} {v : Value}

def Corner (S : Finset ℕ) (x y : Point) :=
  ∀ i : ℕ, x i ≤ y i ∧ y i ≤ x i + if i ∈ S then 1 else 0

theorem Corner.lower (e : Corner (S.erase i) x y) : Corner S x y := by
  intro j
  have u := e j
  simp only [mem_erase] at u
  split_ifs at * <;> tauto

theorem Corner.upper (u : i ∈ S) (e : Corner (S.erase i) (step x i 1) y) : Corner S x y := by
  intro j
  have z := e j
  by_cases w : j=i
  · subst j
    simp [step] at z
    simp [u]
    omega
  simpa [step,w] using z

theorem origin (S : Finset ℕ) (x : Point) : Corner S x x := by
  intro i; exact ⟨le_rfl,Nat.le_add_right _ _⟩

theorem Corner.off (e : Corner S x y) (u : i ∉ S) : y i = x i := by
  have t := e i
  simp [u] at t
  omega

theorem flat (h : i < n) (c : ∀ y, Corner S x y → f i y = v) :
    flux f n S x = 0 := by
  induction n generalizing S x with
  | zero => omega
  | succ n ih =>
    rw [flux]
    by_cases e : i=n
    · subst i
      have t : boundary (fun S x => f n x * flux f n S x) S x = v * boundary (flux f n) S x := by
        unfold boundary
        rw [mul_sum]
        refine sum_congr rfl fun j s => ?_
        change f n (step x j 1) * flux f n (S.erase j) (step x j 1) -
          f n x * flux f n (S.erase j) x = _
        rw [c _ (Corner.upper s (origin _ _)),c _ (origin _ _),diff,mul_sub]
      rw [t,boundary_flux,mul_zero]
    unfold boundary
    apply sum_eq_zero
    intro j s
    have a := ih (by omega : i < n) (S:=S.erase j) (x:=x) (fun y u => c y u.lower)
    have b := ih (by omega : i < n) (S:=S.erase j) (x:=step x j 1) (fun y u => c y (u.upper s))
    simp only [diff,a,b,mul_zero,sub_self]

#print axioms flat

end
end ThreeCubesResearch.HA.Grid
