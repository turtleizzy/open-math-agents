import Dec30LFMixed

/-! Choosing simultaneous least-height representatives of a compatible row. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

def Fiber (n : ℤ) (q : ℕ) (X Y : Vec) :=
  red q Y=red q X ∧ (q:ℤ)^2 ∣ cube Y-n

theorem smaller (q : ℕ) (X : Vec) (s : (q:ℤ)^2 ∣ cube X-n) :
    ∃ Y, Fiber n q X Y ∧ ∀ Z, Fiber n q X Z → sz Y ≤ sz Z := by
  have l : ∃ a : ℕ, ∃ Y, Fiber n q X Y ∧ sz Y=(a:ℤ) :=
    ⟨(sz X).natAbs,X,⟨rfl,s⟩,(Int.natAbs_of_nonneg (sz_nonneg _)).symm⟩
  obtain ⟨Y,f,e⟩ := Nat.find_spec l
  refine ⟨Y,f,fun Z h => ?_⟩
  rw [e,←Int.natAbs_of_nonneg (sz_nonneg Z)]
  exact_mod_cast Nat.find_min' l
    (show ∃ W, Fiber n q X W ∧ sz W=((sz Z).natAbs:ℤ) from
      ⟨Z,h,(Int.natAbs_of_nonneg (sz_nonneg _)).symm⟩)

omit [NeZero q] in
theorem smaller_row (h : DyadicCount.Row n T) :
    ∃ U, DyadicCount.Row n U ∧ ∀ q : ℕ, 0 < q → Fiber n q (T q) (U q) ∧
      ∀ Z, Fiber n q (T q) Z → sz (U q) ≤ sz Z := by
  let good (q : ℕ) (Y : Vec) := 0 < q → Fiber n q (T q) Y ∧
      ∀ Z, Fiber n q (T q) Z → sz Y ≤ sz Z
  have one (q : ℕ) : ∃ Y, good q Y := by
    by_cases p : 0 < q
    · obtain ⟨Y,e⟩ := smaller q _ (h.precise q p)
      exact ⟨Y,fun _ => e⟩
    exact ⟨0,fun l => (p l).elim⟩
  choose U k using one
  refine ⟨U,⟨?_,fun q p => (k q p).1.2⟩,k⟩
  intro q r p s d i
  have e : red q (U r) = red q (U q) := by
    rw [←red_down d,(k r s).1.1,(k q p).1.1,red_down d]
    exact red_eq (h.compatible _ _ p s d)
  exact Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (congrFun e i))

omit [NeZero q] in
theorem coarse_fiber (f : (q:ℤ)^2 ∣ cube X-n) (p : 0 < q) :
    ∃ Y, Fiber n q X Y ∧ sz Y ≤ (q:ℤ)^2 := by
  have d := red_small (pow_pos p 2) X
  rw [Nat.cast_pow] at d
  refine ⟨_,⟨red_down (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)) X,?_⟩,d⟩
  rw [←neg_sub,←Nat.cast_pow]
  apply dvd_neg.mpr
  apply red_level
  rw [Nat.cast_pow,←neg_sub]
  exact dvd_neg.mpr f

#print axioms smaller_row
#print axioms coarse_fiber

end
end ThreeCubesResearch.LF
