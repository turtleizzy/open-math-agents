import Dec30HAPortCount

/-! Obstructions on a fixed finite set of primes and a lower count approaching the one-third exponent, for all ambient representatives. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


open Grid
variable {F : ℕ → Vec → ℤ} {R : ℕ → ℕ → Vec} {L : ℕ} {tP : Grid.Table}

theorem Centered.thin (h : Centered n M p m R) (nc : ∀ z : ℤ, z^3 ≠ n) (pr : p.Prime)
    (mp : 0 < M) (d : 0 < m) :
    ∃ (H : ℕ) (C : ℤ), 0 < H ∧ 0 < C ∧ ∀ Q : ℕ, (∃ j : ℕ, Q=p^j) → C+4 < (Q:ℤ) →
      ∃ g : ℕ, M.Coprime g ∧ 0 < g ∧ Q ≤ 2*H*g ∧ g ≤ Q ∧
        (∃ j : ℕ, g ∣ H^j) ∧ ∀ i < m, ∀ X, Hit n (R i) (g*(Q*Q)) X →
          ((g*(Q*Q):ℕ):ℤ)^4 ≤ C^3*sz X^3 := by
  obtain ⟨H,C,hp,c,f⟩ := h.packet nc pr mp d (show 0 < 2 by decide)
  refine ⟨H,C,hp,c,?_⟩
  intro Q v l
  have t : Q ≤ (Q/2)^2 := by
    have y : 3 ≤ Q/2 := by omega
    have r : Q ≤ 2*(Q/2)+1 := by omega
    nlinarith
  obtain ⟨g,co,gp,u,r,e,a⟩ := f Q v (by omega) 1 (Q/2) (by decide)
    (by simp) (by omega) (by omega) t
  simp only [one_mul] at co gp u r a
  exact ⟨g,co,gp,u,r,e,fun _ z _ b => a.critical r z b⟩

theorem Centered.many (h : Centered n M p m R) (nc : ∀ z : ℤ, z^3 ≠ n) (pr : p.Prime)
    (mp : 0 < M) (d : 0 < m) (r : ℕ) :
    ∃ (H : ℕ) (C : ℤ), 0 < H ∧ 0 < C ∧ ∀ e Q : ℕ,
    Q=(p^e)^(r+1) → C < (Q:ℤ) →
      ∃ S : Finset ℕ, S.card=(p^e)^r/(2*M*H) ∧
      ∀ q ∈ S, 0 < q ∧ Q^3 ≤ 2*H*q ∧ q ≤ Q^3 ∧
        (∃ g, M.Coprime g ∧ q=g*(Q*Q)) ∧
        ∀ i < m, ∀ X, Hit n (R i) q X → (q:ℤ)^4 ≤ C^3*sz X^3 := by
  obtain ⟨H,C,hp,c,f⟩ := h.packet nc pr mp d (Nat.succ_pos r)
  refine ⟨H,C,hp,c,?_⟩
  intro e Q v l
  have sp := Nat.pow_pos (n:=e) pr.pos
  have qp : 0 < Q := by rw [v];positivity
  obtain ⟨G,a,y⟩ := f.count mp hp sp v ⟨e*(r+1),v.trans (pow_mul ..).symm⟩ l
    (Nat.mul_div_le ((p^e)^r) (2*M*H))
  let z (g : ℕ) := g*(Q*Q)
  have inj : Function.Injective z :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos qp qp) e
  refine ⟨G.image z,(card_image_of_injective _ inj).trans a,?_⟩
  intro q u
  obtain ⟨g,t,rfl⟩ := mem_image.mp u
  obtain ⟨co,gp,k,b,s⟩ := y g t
  unfold z
  refine ⟨Nat.mul_pos gp (Nat.mul_pos qp qp),?_,?_,⟨g,co,rfl⟩,fun _ v _ h => s.critical b v h⟩
  · rw [show Q^3=Q*(Q*Q) by ring,←mul_assoc (2*H)]
    exact Nat.mul_le_mul_right _ k
  exact (Nat.mul_le_mul_right _ b).trans_eq (by ring)

#print axioms Centered.thin
#print axioms Centered.many


end Port

end
end ThreeCubesResearch.HA
