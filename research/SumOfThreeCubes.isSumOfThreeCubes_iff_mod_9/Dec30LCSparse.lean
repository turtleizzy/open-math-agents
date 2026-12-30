import Dec30LCClip

/-! The exceptional fraction of vertices with at most one quarter of the coordinates present. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

theorem tilted (S : Finset ℕ) :
    (∑ I ∈ S.powerset, (2:ℕ)^(S \ I).card) = 3^S.card := by
  simpa only [prod_const,one_pow,one_mul,show (1:ℕ)+2=3 by decide] using
    (Finset.prod_add (fun _ => (1:ℕ)) (fun _ => (2:ℕ)) S).symm

theorem sparse (X : Finset (Finset ℕ)) (d : S.card = 8*a)
    (y : ∀ I ∈ X, I ⊆ S ∧ I.card ≤ 2*a) :
    2^a * X.card ≤ S.powerset.card := by
  have e : X ⊆ S.powerset := fun I u => mem_powerset.mpr (y I u).1
  have u : X.card * 2^(6*a) ≤ (3:ℕ)^S.card := calc
    _ = ∑ _i ∈ X, (2:ℕ)^(6*a) := by simp
    _ ≤ ∑ I ∈ X, 2^(S \ I).card := by
      apply sum_le_sum
      intro I i
      obtain ⟨c,t⟩ := y I i
      rw [card_sdiff_of_subset c,d]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := (sum_le_sum_of_subset e).trans_eq (tilted S)
  have z : (3:ℕ)^(8*a) ≤ 2^(13*a) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [d] at u
  rw [card_powerset,d,mul_comm (2^a)]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(5*a))
  rw [mul_assoc,←pow_add,←pow_add,show a+5*a=6*a by omega,show 8*a+5*a=13*a by omega]
  exact u.trans z

#print axioms sparse

end
end ThreeCubesResearch.LC
