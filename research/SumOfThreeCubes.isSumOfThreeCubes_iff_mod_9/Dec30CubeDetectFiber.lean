import Dec30CubeDetectPass
import HBMTranslatedHeckeDegreeOneMertens

/-! Counting the degree-one ideals over a rational prime by the residue test. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {m : ℤ}
open HBMTranslatedHeckeDegreeOneMertens HBMTranslatedHeckeMertens
  HBMTranslatedHeckeAbsolute HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  Filter Topology
open scoped nonZeroDivisors


def index (P : First K) := HBMTranslatedIdealCounting.norm K P.val.val
abbrev Fiber (K : Type) [Field K] [NumberField K] (p : ℕ) := {P : First K // index P=p}

instance fiberFinite : Finite (Fiber K p) := by
  let T := {I : Ideal (𝓞 K) // I.absNorm=p}
  have : Finite T := (Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 K) p).to_subtype
  let f : Fiber K p → T := fun P => ⟨P.val.val.val.val,P.property⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext
    (Subtype.ext (congrArg (fun x : T => x.val) h)))))

theorem Chart.fiber (c : Chart K L m) (u : 0< L) (i : 3 ∣ L) (l : L< p)
    (a : m.natAbs< p) (b : m≠0) :
    Nat.card (Fiber K p)=if Pass L m p then Module.finrank ℚ K else 0 := by
  split
  next h =>
    let : Fact p.Prime := ⟨h.1⟩
    have n : (m:ZMod p)≠0 := by
      rw [Ne,CharP.intCast_eq_zero_iff (ZMod p) p]
      intro d
      have v := Int.natAbs_dvd_natAbs.mpr d
      simp only [Int.natAbs_natCast] at v
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr b) a v
    obtain ⟨z,w⟩ := c.total i n h
    let get (P : Fiber K p) : Above K p :=
      ⟨P.val.val.val.val,P.val.val.property.isPrime,by
        apply (Ideal.liesOver_span_iff P.val.val.property.ne_top (Nat.prime_iff_prime_int.mp h.1)).mpr
        have y : (p:𝓞 K) ∈ P.val.val.val.val := by
          have r := P.val.val.val.val.absNorm_mem
          rw [show P.val.val.val.val.absNorm=p from P.property] at r
          exact r
        simpa using y⟩
    have non (P : Above K p) : P.val≠⊥ :=
      fun e => h.1.ne_zero ((w P).symm.trans (absNorm_eq_zero_iff.mpr e))
    let put (P : Above K p) : Fiber K p :=
      ⟨⟨⟨⟨P.val,mem_nonZeroDivisors_of_ne_zero (non P)⟩,P.property.1.isMaximal (non P)⟩,
        show (P.val.absNorm).Prime by rw [w];exact h.1⟩,w P⟩
    exact (Nat.card_congr (show Fiber K p ≃ Above K p from
      ⟨get,put,fun _ => rfl,fun _ => rfl⟩)).trans z
  next h =>
    have : IsEmpty (Fiber K p) := by
      refine ⟨fun P => ?_⟩
      let : Fact p.Prime := ⟨P.property ▸ P.val.property⟩
      let : P.val.val.val.val.IsMaximal := P.val.val.property
      exact h (c.pass _ (show P.val.val.val.val.absNorm=p from P.property) u l)
    simp

#print axioms Chart.fiber
end

end ThreeCubesResearch.CubeDetect
