import Dec27TriCriterion
import Dec27DicksonExact

/-! One bounded pair of norm multipliers works at all moduli and all
relative accuracies, with the coefficient of θ already exact. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid

variable {n a b m k : ℤ}

theorem choose_fixed (P : ℤ → ℤ → ℤ → ℤ → Prop)
    (avail : ∀ M K : ℤ, M≠0 → 0<K →
      ∃ a b, Allowed n a ∧ Allowed n b ∧ P a b M K)
    (weak : ∀ {a b M K m k : ℤ}, m ∣ M → k≤K → P a b M K → P a b m k) :
    ∃ a b, Allowed n a ∧ Allowed n b ∧ ∀ m k : ℤ, m≠0 → 0<k → P a b m k := by
  classical
  by_contra! bad
  have fail (S : Finset (ℤ × ℤ)) : ∃ M K : ℤ, M≠0 ∧ 0<K ∧
      ∀ p ∈ S, Allowed n p.1 → Allowed n p.2 → ¬P p.1 p.2 M K := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,1,one_ne_zero,one_pos,by simp⟩
    | @insert p S _ ih =>
      obtain ⟨M,K,hM,hK,prev⟩ := ih
      by_cases hh : Allowed n p.1 ∧ Allowed n p.2
      · obtain ⟨m,k,hm,_,h⟩ := bad p.1 p.2 hh.1 hh.2
        refine ⟨M*m,max K k,mul_ne_zero hM hm,hK.trans_le (le_max_left ..),?_⟩
        intro r hr h1 h2 hp
        rcases Finset.mem_insert.mp hr with rfl|mem
        · exact h (weak (dvd_mul_left _ _) (le_max_right ..) hp)
        · exact prev r mem h1 h2 (weak (dvd_mul_right _ _) (le_max_left ..) hp)
      · refine ⟨M,K,hM,hK,?_⟩
        intro r hr h1 h2 hp
        rcases Finset.mem_insert.mp hr with rfl|mem
        · exact hh ⟨h1,h2⟩
        · exact prev r mem h1 h2 hp
  let I := Finset.Icc 1 (6 * |n|)
  obtain ⟨M,K,hM,hK,h⟩ := fail (I ×ˢ I)
  obtain ⟨a,b,ha,hb,e⟩ := avail M K hM hK
  exact h (a,b) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha,Finset.mem_Icc.mpr hb⟩) ha hb e

def Approx (n a b m k : ℤ) :=
  ∃ s x y z A B C, k < |s| ∧ Dickson.Row n m s x y z ∧
    Lift n a b s 1 x y z A B C ∧ 0 < |x+y+z-2*s| ∧ k * |x+y+z-2*s| < |s|

theorem fixed_iff (hn : ReciprocalPlane.Noncube n) :
    (∃ a b, Allowed n a ∧ Allowed n b ∧
      ∀ m k : ℤ, m≠0 → 0<k → Approx n a b m k) ↔
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · rintro ⟨a,b,_,_,H⟩
    obtain ⟨_,_,_,_,_,_,_,_,row,_⟩ := H 1 1 one_ne_zero one_pos
    exact row.admissible
  intro ha
  apply choose_fixed (Approx n)
  · intro M K hM hK
    have nz : n≠0 := by simpa using hn 0
    obtain ⟨s,x,y,z,h,row,h0,h1⟩ := (Dickson.iff_relative nz).mpr ha M hM K K hK
    obtain ⟨a,b,A,B,C,e⟩ := lift hn row.prod
    exact ⟨a,b,e.left,e.right,s,x,y,z,A,B,C,h,row,e,h0,h1⟩
  · rintro a b M K m k hm hk ⟨s,x,y,z,A,B,C,h,row,e,h0,h1⟩
    exact ⟨s,x,y,z,A,B,C,hk.trans_lt h,
      ⟨row.prod,row.sum.of_dvd hm,row.localSol⟩,e,h0,
      (mul_le_mul_of_nonneg_right hk h0.le).trans_lt h1⟩

#print axioms fixed_iff
end ThreeCubesResearch.ThreeFactors
