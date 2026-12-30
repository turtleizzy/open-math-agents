import Dec30HAPortPacket

/-! Disjoint multipliers supply many distinct moduli, even with the good part restricted to an arbitrarily prescribed coprimality class. -/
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

variable {H S J : ℕ}

theorem split_unique (u : a.Coprime H) (v : b.Coprime H) (x : ∃ j : ℕ, g ∣ H^j)
    (y : ∃ j : ℕ, q ∣ H^j) (z : a*g=b*q) : a=b := by
  obtain ⟨j,d⟩ := x
  obtain ⟨k,e⟩ := y
  exact Nat.dvd_antisymm
    ((Nat.Coprime.of_dvd_right e (u.pow_right k)).dvd_of_dvd_mul_right (z ▸ dvd_mul_right a g))
    ((Nat.Coprime.of_dvd_right d (v.pow_right j)).dvd_of_dvd_mul_right (z.symm ▸ dvd_mul_right b q))

theorem Packet.count (h : Packet n C R M p m H (r+1)) (mp : 0 < M) (hp : 0 < H)
    (sp : 0 < S) (w : Q=S^(r+1)) (pow : ∃ j : ℕ, Q=p^j) (large : C < (Q:ℤ))
    (j : 2*M*H*J ≤ S^r) :
    ∃ G : Finset ℕ, G.card=J ∧ ∀ g ∈ G,
      M.Coprime g ∧ 0 < g ∧ Q ≤ 2*H*g ∧ g ≤ Q ∧ Difficult n C R m Q g := by
  let A (i : ℕ) := 1+M*H*i
  have a (i) : (M*H).Coprime (A i) :=
    (Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _)
  have b (i) : M.Coprime (A i) := Nat.Coprime.of_dvd_left (dvd_mul_right ..) (a i)
  have c (i) : (A i).Coprime H := (Nat.Coprime.of_dvd_left (dvd_mul_left ..) (a i)).symm
  have u (i) (l : i < J) : 2*S*A i ≤ Q := by
    have v : A i ≤ M*H*J := by
      have t := Nat.mul_le_mul_left (M*H) (show i+1 ≤ J from l)
      rw [Nat.mul_succ] at t
      have : 0 < M*H := Nat.mul_pos mp hp
      unfold A;omega
    rw [w,pow_succ]
    exact (Nat.mul_le_mul_left (2*S) v).trans
      ((show 2*S*(M*H*J)=2*M*H*J*S by ring).trans_le (Nat.mul_le_mul_right _ j))
  have e (i) (l : i < J) :=
    h Q pow large (A i) S (by unfold A;omega) (b i)
      ((Nat.le_mul_of_pos_left _ (show 0 < 2*S by positivity)).trans (u i l)) (u i l) w.le
  choose! g co gp d v y t using e
  let f (i) := A i*g i
  have inj : Set.InjOn f ↑(range J) := by
    intro i lt j' lt' eq
    have z := split_unique (c i) (c j') (y i (mem_range.mp lt)) (y j' (mem_range.mp lt')) eq
    unfold A at z
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos mp hp) (Nat.add_left_cancel z)
  refine ⟨(range J).image f,(card_image_iff.mpr inj).trans (card_range J),?_⟩
  intro g u
  obtain ⟨i,l,rfl⟩ := mem_image.mp u
  have z := mem_range.mp l
  exact ⟨co i z,gp i z,d i z,v i z,t i z⟩

#print axioms Packet.count


end Port

end
end ThreeCubesResearch.HA
