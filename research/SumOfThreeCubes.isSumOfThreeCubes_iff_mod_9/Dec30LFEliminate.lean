import Dec30LFPencil
import Dec30LFTangent

/-! Every projective contact gives a scalar congruence for the degree-twelve dual form, including at singular primes. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


omit [NeZero q] in
theorem Touch.discriminant (f : (B:ℤ)^2 ∣ cube X-n) (h : Touch n B X V)
    (c : (B:ℤ)^2 ∣ dot V X-z) :
    (B:ℤ)^2 ∣ n^8*dual n z (V 0) (V 1) (V 2) := by
  have mod (y : ℤ) : (B:ℤ)^2 ∣ y ↔ (y:ZMod (B^2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
  have l : (V 0:ZMod (B^2))*X 0 + V 1*X 1 + V 2*X 2 = z := by
    have e := (mod _).mp c
    unfold dot at e
    push_cast at e
    exact sub_eq_zero.mp e
  have t : (n:ZMod (B^2)) = (X 0:ZMod (B^2))^3 + (X 1:ZMod (B^2))^3 + (X 2:ZMod (B^2))^3 := by
    have e := (mod _).mp f
    unfold cube at e
    push_cast at e
    exact (sub_eq_zero.mp e).symm
  have r : (B:ZMod (B^2))^2 = 0 := by
    rw [←Nat.cast_pow,ZMod.natCast_self]
  have g (i : Fin 3) : ∃ w : ZMod (B^2), (n:ZMod (B^2))*(V i:ZMod (B^2)) =
      (z:ZMod (B^2))*(X i:ZMod (B^2))^2+(B:ZMod (B^2))*w := by
    obtain ⟨u,k⟩ := h i
    have k' := congrArg (fun x : ℤ => (x:ZMod (B^2))) k
    unfold dot at k'
    push_cast at k'
    rw [l] at k'
    exact ⟨u,by linear_combination k'⟩
  rw [mod]
  unfold dual disc quad
  push_cast
  exact disc_contact r t (g 0).choose_spec (g 1).choose_spec (g 2).choose_spec l

omit [NeZero q] in
theorem Touch.unscaled (f : (B:ℤ)^2 ∣ cube X-n) (h : Touch n B X V)
    (c : (B:ℤ)^2 ∣ dot V X-z) (p : IsCoprime (B:ℤ) n) :
    (B:ℤ)^2 ∣ dual n z (V 0) (V 1) (V 2) :=
  p.pow.dvd_of_dvd_mul_left (h.discriminant f c)

#print axioms Touch.discriminant
#print axioms Touch.unscaled

end
end ThreeCubesResearch.LF
