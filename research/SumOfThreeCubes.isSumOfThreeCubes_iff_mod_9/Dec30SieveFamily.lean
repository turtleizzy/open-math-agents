import Dec30SieveMerge

/-! Counting the reduced classes and checking the shifted coprimality conditions. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

def Large (L : ℕ) (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p ∧ L+4< p

theorem Large.primes (h : Large L S) : Primes S := fun p i => (h p i).1

theorem construct (u : 0< L) (g : Large L S) :
    ∃ A : Finset (ZMod (modulus S * L)), family L S A ∧
      density A = (∏ p ∈ S, loss p) / (L.totient:ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show modulus ∅=1 by simp [modulus],one_mul]
    exact ⟨{1},by simp [family],by simp [density]⟩
  | @insert p S h ih =>
    have a : Large L S := fun j i => g j (mem_insert_of_mem i)
    obtain ⟨b,v⟩ := g p (mem_insert_self _ _)
    have cop : p.Coprime (modulus S * L) := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.prod_right
        intro r i
        exact (Nat.coprime_primes b (a r i).1).mpr (by rintro rfl;contradiction)
      exact b.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt u (by omega))
    let : Fact p.Prime := ⟨b⟩
    obtain ⟨A,⟨i,j⟩,k⟩ := ih a
    rw [show modulus (insert p S)*L=p*(modulus S*L) by
      rw [modulus,prod_insert h,mul_assoc,modulus]]
    refine ⟨both cop (pool p) A,⟨both_units cop ?_ i,?_⟩,?_⟩
    · intro x hx
      exact isUnit_iff_ne_zero.mpr (mem_erase.mp (mem_erase.mp hx).2).1
    · intro x hx
      obtain ⟨d,e⟩ := both_mem cop hx
      refine ⟨(j x e).1,?_⟩
      intro q t
      rcases mem_insert.mp t with rfl|m
      · exact (mem_erase.mp d).1
      exact (j x e).2 q m
    rw [both_density,pool_density,k,prod_insert h,mul_div_assoc]

theorem ready_pick {A : Finset (ZMod M)} (h : family L S A) {N : ℕ} (t : p ∈ pick A N) :
    Ready S p ∧ (p:ZMod L)=1 ∧ p≤ N := by
  obtain ⟨i,j⟩ := mem_filter.mp t
  obtain ⟨e,r⟩ := h.2 p j.2
  refine ⟨⟨j.1,?_⟩,e,(mem_Icc.mp i).2⟩
  intro q m v
  have z := (ZMod.natCast_eq_zero_iff (p-1) q).mpr v
  rw [Nat.cast_sub j.1.one_le,Nat.cast_one,sub_eq_zero] at z
  exact r q m z

#print axioms construct
#print axioms ready_pick

end

end ThreeCubesResearch.Sieve
