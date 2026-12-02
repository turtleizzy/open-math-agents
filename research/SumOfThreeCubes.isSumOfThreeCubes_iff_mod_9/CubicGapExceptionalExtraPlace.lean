import CubicGapExceptionalPlaceSelection

/-! Simultaneous rational approximation with a distinguished extra prime.
The auxiliary residue condition and the old small-prime windows may be given
separately. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalExtraPlace
open CubicGapRationalPlaces Set
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem vector {m : ℕ} (S : Finset Nat.Primes) (q : Nat.Primes) (out : q∉S)
    (D : Set (Fin m→ℝ)) (A : Set (Fin m→ℚ_[q.1])) (B : (p : S)→Set (Fin m→ℚ_[p.1.1]))
    (d₀ : IsOpen D) (d₁ : D.Nonempty) (a₀ : IsOpen A) (a₁ : A.Nonempty)
    (b₀ : ∀ p, IsOpen (B p)) (b₁ : ∀ p, (B p).Nonempty) :
    ∃ X : Fin m→ℚ, (fun i => (X i:ℝ))∈D ∧ (fun i => (X i:ℚ_[q.1]))∈A ∧
       ∀ p : S, (fun i => (X i:ℚ_[p.1.1]))∈B p := by
  let w : Option (Option S)→Place := Option.map (Option.elim' q Subtype.val)
  have inner : Function.Injective (Option.elim' q Subtype.val : Option S→Nat.Primes) := by
    intro i j eqn
    cases i with
    | none => cases j with
      | none => rfl
      | some b =>
        change q=b.val at eqn
        exact False.elim (out (eqn.symm ▸ b.2))
    | some a => cases j with
      | none =>
        change a.val=q at eqn
        exact False.elim (out (eqn ▸ a.2))
      | some b => exact congrArg some (Subtype.ext eqn)
  have inj : Function.Injective w := by
    intro a b eqn
    cases a <;> cases b <;> simp_all [w,inner.eq_iff]
  let W (i : Option (Option S)) : Set (Fin m→fieldAt (w i)) := match i with
    | none => D
    | some none => A
    | some (some p) => B p
  have op (i) : IsOpen (W i) := by
    rcases i with _|⟨_|p⟩
    · exact d₀
    · exact a₀
    · exact b₀ p
  have hit (i) : (W i).Nonempty := by
    rcases i with _|⟨_|p⟩
    · exact d₁
    · exact a₁
    · exact b₁ p
  choose Z hz using hit
  let gr (p : Option (Option S)) (X : Fin m→(j : Option (Option S))→fieldAt (w j)) := fun i => X i p
  have co (p) : Continuous (gr p) := continuous_pi fun i => (continuous_apply p).comp (continuous_apply i)
  have all := isOpen_iInter_of_finite fun p => (op p).preimage (co p)
  have mem : (fun (i : Fin m) (p : Option (Option S)) => Z p i)∈⋂ p, (gr p) ⁻¹' W p := Set.mem_iInter.mpr hz
  obtain ⟨X,chosen⟩ := (DenseRange.piMap fun _ : Fin m => dense w inj).exists_mem_open all ⟨_,mem⟩
  exact ⟨X,Set.mem_iInter.mp chosen none,Set.mem_iInter.mp chosen (some none),
    fun p => Set.mem_iInter.mp chosen (some (some p))⟩

#print axioms vector
end ThreeCubesResearch.CubicGapExceptionalExtraPlace
