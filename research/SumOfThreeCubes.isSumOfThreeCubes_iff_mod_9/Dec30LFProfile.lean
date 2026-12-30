import Dec30LFNecessary
import Dec30QCDrawLimit

/-! Compactness of consistent residues from separately chosen tops of arbitrarily large finite divisor tests. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

open Filter

/-- A sequence at single precision, with a single choice of C. -/
structure Profile (n C : ℤ) (U : ℕ → Vec) : Prop where
  pos : 0 < C
  small : ∀ q : ℕ, 0 < q → sz (U q) ≤ q
  level : ∀ q : ℕ, 0 < q → (q:ℤ) ∣ n-cube (U q)
  reduce : ∀ q Q : ℕ, 0 < q → q ∣ Q → 0 < Q → red q (U Q) = U q
  test : ∀ q : ℕ, [NeZero q] → Test n C q (U q)

theorem residue_limit (X : ℕ → Vec) (q : ℕ) :
    ∃ A : Vec, ∀ᶠ i in QC.Draw.U, 0 < q → red q (X i) = A := by
  by_cases p : 0 < q
  · have l : (1:ℤ) ≤ q := by exact_mod_cast p
    obtain ⟨T,t⟩ := QC.Draw.stabilize (q:=q) (fun i => red q (X i))
      (fun i => (red_small p _).trans (le_self_pow₀ l (by decide)))
    exact ⟨T,t.mono fun _ h _ => h⟩
  exact ⟨0,Eventually.of_forall fun _ h => (p h).elim⟩

theorem Search.profile (h : Search n) : ∃ C U, Profile n C U := by
  obtain ⟨c,p,k⟩ := h
  choose X _b e g using fun i => k (Nat.factorial i) (Nat.factorial_pos i)
  choose U f₀ using residue_limit X
  have f (q) (h : 0 < q) : ∀ᶠ i in QC.Draw.U, red q (X i) = U q :=
    (f₀ q).mono fun _ u => u h
  refine ⟨c,U,p,?_,?_,?_,?_⟩
  · intro q v
    obtain ⟨i,w⟩ := (f q v).exists
    rw [←w]
    exact red_small v _
  · intro q v
    obtain ⟨i,w,d⟩ := ((f q v).and (QC.Draw.large v)).exists
    rw [←w]
    exact red_level ((Int.natCast_dvd_natCast.mpr d).trans (e i))
  · intro q Q v d l
    obtain ⟨i,w,s⟩ := ((f q v).and (f Q l)).exists
    rw [←w,←s,red_down d]
  intro q z
  have v := NeZero.pos q
  obtain ⟨i,w,d⟩ := ((f q v).and (QC.Draw.large v)).exists
  rw [←w]
  exact g i q d z

#print axioms Search.profile

end
end ThreeCubesResearch.LF
