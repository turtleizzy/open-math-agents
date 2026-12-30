import Dec30NXStepCubic

/-! The simultaneous square estimate applies to any finite set of nonzero shifts. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {p : ℕ} [hp : Fact p.Prime]

theorem units (w : 4<p) : (4:ZMod p)≠0 ∧ (3:ZMod p)≠0 := by
  constructor
  · have i : ¬p∣4 := fun j => not_le.mpr w (Nat.le_of_dvd (by decide) j)
    simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 4).mp i
  have i : ¬p∣3 := fun j => (by omega : ¬p≤3) (Nat.le_of_dvd (by decide) j)
  simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 3).mp i

theorem test_map (q : 4<p) (N v : ZMod p) :
    (test N v).map (emb p)= test (emb p N) (emb p v) := by
  simp [test,map_ofNat]

theorem test_many (q : 4<p) (N : ZMod p) {s : Finset (ZMod p)}
    (u : ∀ v ∈ s, v≠0) {r : ℕ} (w : s.card≤r) :
    Many (test N) s (3*r) := by
  intro t i a
  constructor
  · calc
      _ ≤ ∑ v ∈ t, (test N v).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _v ∈ t, 3 := Finset.sum_le_sum (fun v _ => test_degree _ _)
      _ ≤ 3*r := by
        rw [Finset.sum_const,smul_eq_mul]
        have := (Finset.card_le_card i).trans w
        omega
  classical
  obtain ⟨v,l⟩ := a
  have j : (4:Closure p)≠0 := by
    have g := (_root_.map_ne_zero (emb p)).mpr (units q).1
    rw [map_ofNat] at g
    exact g
  have k : (3:Closure p)≠0 := by
    have g := (_root_.map_ne_zero (emb p)).mpr (units q).2
    rw [map_ofNat] at g
    exact g
  have e (b) (d : b ∈ t) := (_root_.map_ne_zero (emb p)).mpr (u b (i d))
  obtain ⟨z,g⟩ := IsAlgClosed.exists_pow_nat_eq (emb p N-emb p v/4) (by decide : 0<3)
  refine ⟨z,?_⟩
  rw [Polynomial.map_prod]
  simp_rw [test_map q]
  let f := fun b => test (emb p N) (emb p b)
  have y : (∏ b ∈ t.erase v, f b).eval z≠0 := by
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro b d
    obtain ⟨h,c⟩ := Finset.mem_erase.mp d
    intro r
    have m := (test_zero j k (e b c)).mp r
    exact h ((emb p).injective ((div_left_inj' j).mp (sub_right_injective (m.symm.trans g))))
  have n : (∏ b ∈ t, f b)≠0 := Finset.prod_ne_zero_iff.mpr (fun b d => test_ne j k (e b d) _)
  rw [←Finset.mul_prod_erase _ f l] at n ⊢
  rw [rootMultiplicity_mul n,rootMultiplicity_eq_zero y,add_zero]
  exact test_odd j k (e v l) g

#print axioms test_many

end Step

end ThreeCubesResearch.NX
