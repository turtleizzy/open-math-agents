import Dec30CubeDetectDistinguish
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia

/-! At a split prime all inertia degrees are one. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {m : ℤ}
variable [hp : Fact p.Prime]

abbrev Above (K : Type) [Field K] (p : ℕ) := (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)

theorem Chart.total (c : Chart K L m) (i : 3 ∣ L) (n : (m:ZMod p)≠0)
    (h : Pass L m p) :
    Nat.card (Above K p)=Module.finrank ℚ K ∧
      ∀ P : Above K p, P.val.absNorm=p := by
  let J := Ideal.span {(p:ℤ)}
  let : Fintype (Above K p) :=
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) J).fintype
  let f (P : Above K p) := P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ
  have a (P : Above K p) : 1≤ f P := by
    let : P.val.IsPrime := P.property.1
    exact Nat.mul_pos (ramificationIdx_pos ..) (inertiaDeg_pos ..)
  have b : ∑ P : Above K p, f P=Module.finrank ℚ K :=
    (Ideal.sum_ramification_inertia_eq_finrank J (𝓞 K)).trans (RingOfIntegers.rank K)
  have d : (∑ _P : Above K p, 1 : ℕ)=Nat.card (Above K p) := by simp [Nat.card_eq_fintype_card]
  have l := c.lower i n h
  have e : Nat.card (Above K p)=Module.finrank ℚ K := by
    refine le_antisymm ?_ l
    rw [←b,←d]
    exact sum_le_sum fun P _ => a P
  refine ⟨e,?_⟩
  intro P
  have t : f P≤1 := by
    by_contra! t
    have w := sum_lt_sum (fun q _ => a q) ⟨P,mem_univ _,t⟩
    rw [d,b,e] at w
    exact lt_irrefl _ w
  let : P.val.IsPrime := P.property.1
  let : P.val.LiesOver J := P.property.2
  have y := le_trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos P.val ℤ)) t
  have u := le_antisymm y (inertiaDeg_pos P.val ℤ)
  have w := Ideal.pow_inertiaDeg p P.val
  rw [u,pow_one] at w
  exact w.symm

#print axioms Chart.total

end

end ThreeCubesResearch.CubeDetect
