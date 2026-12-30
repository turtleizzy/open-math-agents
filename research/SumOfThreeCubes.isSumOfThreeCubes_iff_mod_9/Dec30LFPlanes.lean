import Dec30LFRoom

/-! The criterion in terms of integer dot products with projective contact. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open SumOfThreeCubes

theorem Planes.search (p : Planes n) : Search n := by
  obtain ⟨K,k,top⟩ := p
  refine ⟨48^3*K,by positivity,?_⟩
  intro L l
  obtain ⟨X,f,h⟩ := top L l
  refine ⟨red L X,red_small l X,red_level ?_,?_⟩
  · rw [←neg_sub]
    exact dvd_neg.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans f)
  intro q d e
  rw [red_down d]
  exact checks_of_faces h k ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr d) 2).trans f) d

theorem planes_iff : Planes n ↔ Critical n :=
  ⟨fun h => search_iff.mp h.search,planes_of_critical⟩

theorem planes_criterion (d : ∀ n : ℤ, DensityClaim n) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Planes n := by
  rw [criterion d]
  exact ⟨fun h n e => planes_iff.mpr (search_iff.mp (h n e)),fun h n e => (h n e).search⟩

#print axioms Planes.search
#print axioms planes_iff
#print axioms planes_criterion

end
end ThreeCubesResearch.LF
