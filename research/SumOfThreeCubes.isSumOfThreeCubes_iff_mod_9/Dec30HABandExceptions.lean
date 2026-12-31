import Dec30HABandCount

/-! A power-saving exceptional-set statement for the best hit in a finite list, allowing a small increase in the height exponent. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


def Covers (n : ℤ) (P : ℕ → ℕ → Vec) (m R : ℕ) :=
  ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, ∃ S : Finset ℕ,
    S.card^(3*R+2) ≤ C*X ∧ ∀ q : ℕ, 0 < q → q ≤ X → q ∉ S →
    ∃ i < m, ∃ Y, Hit n (P i) q Y ∧ sz Y^(18*R) ≤ (C:ℤ)*(q:ℤ)^(24*R+1)

theorem absorb (c : a ≤ q) (p : 0 < q)
    (h : sz X^(18*R) ≤ (a:ℤ)*(q:ℤ)^(24*R+1)) :
    tiny R q X := by
  unfold tiny
  apply le_of_sq_le_sq _ (by positivity)
  rw [←pow_mul,←pow_mul,show 9*R*2=18*R by omega,show (12*R+1)*2=24*R+1+1 by omega,
    pow_succ']
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity))

theorem exception_size {E : Finset ℕ} (b : 2^(3*R+2)*a < N) (np : 0 < N)
    (e : E.card^(3*R+2) ≤ a * N^(3*R+1)) : 2*E.card < N := by
  have f := Nat.mul_le_mul_left (2^(3*R+2)) e
  rw [←mul_pow,←mul_assoc] at f
  have u := f.trans_lt (Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos np))
  rw [←pow_succ'] at u
  exact lt_of_not_ge (fun v => u.not_ge (Nat.pow_le_pow_left v _))

theorem incompatible {S E : Finset ℕ} (rp : 0 < R) (n0 : 4 ≤ N) (l : 2^(3*R+2)*a < N)
    (q0 : N^(2*R) ≤ q) (q1 : q ≤ N^(3*R)) (sc : S.card^2 ≤ N)
    (large : ∀ b : ℕ, 0 < b → b ≤ N → b ∉ S → ∀ i < m, ∀ X,
      Hit n (P i) (q*b) X → ((q*b:ℕ):ℤ)^(12*R+1) < sz X^(9*R))
    (e : E.card^(3*R+2) ≤ a*N^(3*R+1))
    (hit : ∀ t : ℕ, 0 < t → t ≤ N^(3*R+1) → t ∉ E →
      ∃ i < m, ∃ X, Hit n (P i) t X ∧ sz X^(18*R) ≤ (a:ℤ)*(t:ℤ)^(24*R+1)) :
    False := by
  have np : 0 < N := by omega
  have low := (Nat.le_self_pow (by omega : 2*R ≠ 0) N).trans q0
  have qp : 0 < q := np.trans_le low
  have d : 2*S.card ≤ N := by
    by_cases u : S.card ≤ 1
    · omega
    nlinarith
  have g := exception_size l np e
  let I := Icc 1 N
  let J := I \ S
  let f (b : ℕ) := q*b
  have sub : J.image f ⊆ E := by
    intro t z
    obtain ⟨b,v,rfl⟩ := mem_image.mp z
    obtain ⟨i,u⟩ := mem_sdiff.mp v
    obtain ⟨p,h⟩ := mem_Icc.mp i
    by_contra no
    have bp : 0 < b := p
    have top : f b ≤ N^(3*R+1) := by rw [pow_succ];exact Nat.mul_le_mul q1 h
    have pp := Nat.mul_pos qp bp
    obtain ⟨j,k,X,c,y⟩ := hit _ pp top no
    have cm : a ≤ q*b := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(3*R+2))).trans
      ((l.le.trans low).trans (Nat.le_mul_of_pos_right q bp))
    exact (large b bp h u j k X c).not_ge (absorb cm pp y)
  have z := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective f from
    fun _ _ e => Nat.eq_of_mul_eq_mul_left qp e)] at z
  have t : I.card=N := by simp [I]
  have j := card_le_card (show I ⊆ J ∪ S by
    intro i u
    by_cases c : i∈S
    · exact mem_union_right _ c
    · exact mem_union_left _ (mem_sdiff.mpr ⟨u,c⟩))
  have := card_union_le J S
  omega

#print axioms incompatible


end Band

end
end ThreeCubesResearch.HA
