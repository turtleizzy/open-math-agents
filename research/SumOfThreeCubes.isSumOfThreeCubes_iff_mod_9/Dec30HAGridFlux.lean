import Mathlib

/-! An elementary parity count for cubical cochains on a lattice grid. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

abbrev Point := ℕ → ℕ
abbrev Value := ZMod 2
abbrev Signal := Point → Value
abbrev Data := ℕ → Signal

def step (x : Point) (i a : ℕ) : Point := fun j => x j + if j=i then a else 0

theorem step_comm (x : Point) (i a j b : ℕ) :
    step (step x i a) j b = step (step x j b) i a := by
  funext k
  unfold step
  omega

theorem step_add (x : Point) (i a b : ℕ) :
    step (step x i a) i b = step x i (a+b) := by
  funext k
  by_cases e : k=i <;> simp [step,e,add_assoc]

@[simp] theorem step_zero (x : Point) (i : ℕ) : step x i 0 = x := by
  funext k
  simp [step]

def diff (i : ℕ) (h : Signal) : Signal := fun x => h (step x i 1) - h x

theorem diff_comm (h : Signal) (i j : ℕ) : diff i (diff j h) = diff j (diff i h) := by
  funext x
  simp only [diff]
  rw [step_comm x i 1 j 1]
  ring

def boundary (g : Finset ℕ → Signal) (S : Finset ℕ) : Signal :=
  fun x => ∑ i ∈ S, diff i (g (S.erase i)) x

theorem paired (S : Finset ℕ) (g : ℕ → ℕ → Value) (e : ∀ i j, g i j = g j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, g i j = 0 := by
  let h (i j : ℕ) := if i=j then (0:Value) else g i j
  have y (i) : ∑ j ∈ S.erase i, g i j = ∑ j ∈ S, h i j := by
    rw [←sum_erase S (f:=h i) (show h i i = 0 by simp [h])]
    exact sum_congr rfl (fun j l => by simp [h,(mem_erase.mp l).1.symm])
  simp only [y]
  rw [←sum_product']
  refine sum_involution (fun a _ => a.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ _
    by_cases z : i=j
    · simp [h,z]
    simp [h,z,Ne.symm z,e i j,CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ _ n v
    have w : j=i := congrArg Prod.fst v
    exact n (by simp [h,w])
  rintro ⟨i,j⟩ a
  exact mem_product.mpr (mem_product.mp a).symm

theorem boundary_twice (g : Finset ℕ → Signal) (S : Finset ℕ) (x : Point) :
    boundary (boundary g) S x = 0 := by
  let f (i j : ℕ) := diff i (diff j (g ((S.erase i).erase j))) x
  have e (i j) : f i j = f j i := by unfold f; rw [erase_right_comm,diff_comm]
  rw [←paired S f e]
  unfold boundary
  apply sum_congr rfl
  intro i _
  simp only [diff,←sum_sub_distrib,f]

/-- Degree on a face with coordinate set S, using the first n labels. -/
def flux (f : Data) : ℕ → Finset ℕ → Signal
  | 0 => fun _ _ => 1
  | n+1 => boundary (fun S x => f n x * flux f n S x)

theorem boundary_flux (f : Data) (n : ℕ) (S : Finset ℕ) (x : Point) :
    boundary (flux f n) S x = 0 := by
  cases n with
  | zero => simp [flux,boundary,diff]
  | succ n => exact boundary_twice _ _ _

#print axioms boundary_flux

end
end ThreeCubesResearch.HA.Grid
