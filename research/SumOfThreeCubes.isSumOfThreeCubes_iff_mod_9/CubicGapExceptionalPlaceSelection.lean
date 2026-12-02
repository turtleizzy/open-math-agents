import CubicGapRationalPlaces
import CubicGapExceptionalLocalWindows

/-! Rational simultaneous selection in actual real and p-adic vector
windows. The modulus primes form an arbitrary finite set. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPlaceSelection
open CubicGapRationalPlaces Set
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem vector {m : ℕ} (S : Finset Nat.Primes) (realWindow : Set (Fin m→ℝ))
    (finiteWindow : (p : S)→Set (Fin m→ℚ_[p.1.1]))
    (ro : IsOpen realWindow) (rh : realWindow.Nonempty)
    (fo : ∀ p, IsOpen (finiteWindow p)) (fh : ∀ p, (finiteWindow p).Nonempty) :
    ∃ X : Fin m→ℚ, (fun i => (X i:ℝ))∈realWindow ∧ ∀ p : S, (fun i => (X i:ℚ_[p.1.1]))∈finiteWindow p := by
  let w : Option S→Place := Option.map Subtype.val
  have inj : Function.Injective w := by
    intro a b eqn; cases a <;> cases b <;> simp_all [w]
  let windows (p : Option S) : Set (Fin m→fieldAt (w p)) := match p with
    | none => realWindow
    | some p => finiteWindow p
  have op (p : Option S) : IsOpen (windows p) := by cases p with
    | none => exact ro
    | some p => exact fo p
  have hit (p : Option S) : (windows p).Nonempty := by cases p with
    | none => exact rh
    | some p => exact fh p
  choose W hw using hit
  let g (p : Option S) (X : Fin m→(j : Option S)→fieldAt (w j)) := fun i => X i p
  have cont (p) : Continuous (g p) := by
    apply continuous_pi; intro i; exact (continuous_apply p).comp (continuous_apply i)
  have all := isOpen_iInter_of_finite fun p => (op p).preimage (cont p)
  have mem : (fun (i : Fin m) (p : Option S) => W p i)∈⋂ p, (g p) ⁻¹' windows p := Set.mem_iInter.mpr hw
  obtain ⟨X,chosen⟩ := (DenseRange.piMap fun _ : Fin m => dense w inj).exists_mem_open all ⟨_,mem⟩
  exact ⟨X,Set.mem_iInter.mp chosen none,fun p => Set.mem_iInter.mp chosen (some p)⟩

#print axioms vector
end ThreeCubesResearch.CubicGapExceptionalPlaceSelection
