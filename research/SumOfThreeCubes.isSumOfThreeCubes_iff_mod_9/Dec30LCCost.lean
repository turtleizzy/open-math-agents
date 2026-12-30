import Dec30LCWindow

/-! All products fit the one-prime window with room for the common prime and the prescribed translates. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

set_option exponentiation.threshold 1433700

theorem Scale.small (g : Scale a b) (y : 1 ≤ b) :
    64*(b:ℤ)^1400000 < threshold (8*a+1) := by
  have h : b^1400000 ≤ 2^(a^4*1400) := by
    rw [pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left g.left 1400)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right y (by decide)
  have l : 6+a^4*1400 < (8*a+1)^4 := by
    have j : 1 ≤ a^4 := one_le_pow₀ ((show 1 ≤ 65536 by decide).trans g.big)
    have w := Nat.pow_le_pow_left (show 8*a ≤ 8*a+1 by omega) 4
    rw [mul_pow] at w
    omega
  have k : 64*b^1400000 < 2^((8*a+1)^4) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 64 h)
    rw [show 64=(2:ℕ)^6 by decide,←pow_add]
    exact (Nat.pow_lt_pow_iff_right (by decide)).mpr l
  unfold threshold
  exact_mod_cast k

theorem Scale.len (g : Scale a b) (y : 2682 ≤ b)
    (s : n.natAbs ≤ b) (l : q ≤ 2^(670*b)) :
    3*(q:ℤ)^4+|n| ≤ 2^(2^(a^4):ℕ) := by
  have t : 2+670*b*4 ≤ 2^(a^4) := by
    have v : 2682*b ≤ b^2 := by rw [sq];exact Nat.mul_le_mul_right _ y
    exact (show 2+670*b*4 ≤ b^2 by omega).trans ((Nat.pow_le_pow_right
      (by omega) (by decide : 2 ≤ 1024)).trans g.left)
  have c : n.natAbs ≤ 2^(670*b*4) := s.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  have k : 3*q^4+n.natAbs ≤ 2^(2^(a^4):ℕ) := by
    have j := Nat.pow_le_pow_left l 4
    rw [←pow_mul] at j
    apply le_trans _ (Nat.pow_le_pow_right (by decide) t)
    rw [pow_add]
    omega
  rw [←Int.natCast_natAbs]
  exact_mod_cast k

theorem Scale.product (g : Scale a b) (s : I ⊆ bits a E) : (∏ p ∈ I, p) ≤ 2^b := by
  obtain ⟨h,d,_⟩ := g.allowance
  let e := powerCost a
  have l (p : ℕ) (i : p ∈ I) : p ≤ 2^e :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp (s i)).1).1
  have t : I.card ≤ 2^e+1 := by
    rw [←card_range (2^e+1)]
    exact card_le_card (fun _ i => mem_range.mpr (Nat.lt_succ_of_le (l _ i)))
  apply (prod_le_pow_card I id (2^e) l).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ d
  have y : 2^e+1 ≤ 2^(2*e) := by
    have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e+1 ≤ 2*e by change 16 ≤ e at h; omega)
    rw [pow_succ] at v
    have := Nat.two_pow_pos e
    omega
  change e*I.card ≤ 2^(3*e)
  rw [show 3*e=e+2*e by omega,pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (t.trans y)

#print axioms Scale.small
#print axioms Scale.len
#print axioms Scale.product

end
end ThreeCubesResearch.LC
