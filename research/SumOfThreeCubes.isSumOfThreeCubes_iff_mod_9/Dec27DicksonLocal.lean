import Dec27Dickson
import TotalSumLocalProgression
import Dec27MxSupport

/-! Choosing a sextic total with integral points everywhere locally. -/

namespace ThreeCubesResearch.Dickson
open TotalSumSpectralStrip TotalSumLocalSeeds GUCone.Approx

def Local (n S : ℤ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y : ℤ_[p], cubic (S:ℤ_[p]) x y = n

private theorem other_small :
    (∀ n : ZMod 2, smooth 2 n n) ∧
    (∀ n : ZMod 5, smooth 5 n n) ∧
    (∀ n : ZMod 7, smooth 7 n n) := by decide +kernel

theorem plane {n S : ℤ} (h : S ≡ n [ZMOD 70])
    (h3 : ∃ x y : ℤ_[3], cubic (S:ℤ_[3]) x y = n) : Local n S := by
  have n2 : (3 : ZMod 2) ≠ 0 := by decide
  have n5 : (3 : ZMod 5) ≠ 0 := by decide
  have n7 : (3 : ZMod 7) ≠ 0 := by decide
  intro p hp
  by_cases big : 11 ≤ p
  · exact TotalSumGoodPlaces.padic big S n
  have pp := hp.out
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> tauto
  rcases cases with rfl|rfl|rfl|rfl
  · apply TotalSumGoodPlaces.lift S n n2
    rw [(ZMod.intCast_eq_intCast_iff S n 2).mpr (h.of_dvd (by decide))]
    exact other_small.1 _
  · exact h3
  · apply TotalSumGoodPlaces.lift S n n5
    rw [(ZMod.intCast_eq_intCast_iff S n 5).mpr (h.of_dvd (by decide))]
    exact other_small.2.1 _
  · apply TotalSumGoodPlaces.lift S n n7
    rw [(ZMod.intCast_eq_intCast_iff S n 7).mpr (h.of_dvd (by decide))]
    exact other_small.2.2 _

theorem wild_target {n : ℤ} (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ s : ℤ, (9∣n → s=0) ∧ s ≡ n [ZMOD 3] ∧
      ∀ S : ℤ, S ≡ s [ZMOD 27] → ∃ x y : ℤ_[3], cubic (S:ℤ_[3]) x y = n := by
  by_cases h : 9∣n
  · refine ⟨0,fun _ => rfl,by unfold Int.ModEq;omega,fun S hS => ?_⟩
    obtain ⟨y,e⟩ := nine_plane S n (by unfold Int.ModEq at hS;omega) h
    exact ⟨1,y,e⟩
  obtain ⟨s,hs⟩ := TotalSumLocalProgression.at_three n h4 h5
  refine ⟨s,fun k => (h k).elim,?_,fun S he => hs S he.symm.dvd⟩
  obtain ⟨x,y,e⟩ := hs s (by simp)
  have e' := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) e
  have e3 : ∀ z : ZMod 3, z^3=z := by decide
  unfold cubic at e'
  simp only [map_add,map_sub,map_intCast,map_pow,e3] at e'
  apply (ZMod.intCast_eq_intCast_iff s n 3).mp
  linear_combination e'

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 7500 in
private theorem ready_table : ∀ n s : ZMod 27, 9*s=9*n → (3*n=0 → s=0) →
    ∃ l : ZMod 27, 9*P n l=9 ∧ P n l * s = top n l 1 := by
  decide +kernel

theorem prepare27 {n : ℤ} (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ s l : ℤ, 2 ≤ l ∧ 70 ∣ l ∧ P n l ≡ 1 [ZMOD 3] ∧
       P n l * s ≡ top n l 1 [ZMOD 27] ∧
       ∀ S : ℤ, S ≡ s [ZMOD 27] → S ≡ n [ZMOD 70] → Local n S := by
  obtain ⟨s,sw,s3,loc⟩ := wild_target h4 h5
  have e : 9*(s:ZMod 27)=9*(n:ZMod 27) := by
    have hh := (ZMod.intCast_eq_intCast_iff (9*s) (9*n) 27).mpr
      (by unfold Int.ModEq at *; omega)
    push_cast at hh
    exact hh
  have f : 3*(n:ZMod 27)=0 → (s:ZMod 27)=0 := by
    intro he
    have hh : 27 ∣ 3*n := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*n) 27).mp (by push_cast; exact he)
    rw [sw (by omega),Int.cast_zero]
  obtain ⟨v,hv,ev⟩ := ready_table n s e f
  let l : ℤ := 70*(22*(v.val:ℤ)+27)
  have hl : (l:ZMod 27)=v := by
    dsimp [l]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have : ∀ z : ZMod 27, 70*(22*z+27)=z := by decide +kernel
    exact this _
  refine ⟨s,l,by unfold l; omega,⟨_,rfl⟩,?_,?_,fun S hs e => plane e (loc S hs)⟩
  · have hh : 9*P n l ≡ 9 [ZMOD 27] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ 27).mp
      unfold P r at *
      push_cast
      rw [hl]
      exact hv
    unfold Int.ModEq at *
    omega
  · apply (ZMod.intCast_eq_intCast_iff _ _ 27).mp
    unfold top mid P L r at *
    push_cast
    rw [hl]
    exact ev

#print axioms prepare27
end ThreeCubesResearch.Dickson
