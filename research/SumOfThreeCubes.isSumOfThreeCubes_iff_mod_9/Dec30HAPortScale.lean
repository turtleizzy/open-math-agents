import Dec30HAPortEscape

/-! After choosing the common multiplier, round the remaining part of the modulus on the grid. -/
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

def Difficult (n C : ℤ) (R : ℕ → ℕ → Vec) (m Q g : ℕ) :=
  ∀ i < m, ∀ X, Hit n (R i) (g*(Q*Q)) X → (Q:ℤ)^4 ≤ C*sz X

theorem Difficult.critical (e : Difficult n C R m Q g) (w : g ≤ Q)
    (u : i < m) (h : Hit n (R i) (g*(Q*Q)) X) :
    ((g*(Q*Q):ℕ):ℤ)^4 ≤ C^3*sz X^3 := by
  have z : ((g*(Q*Q):ℕ):ℤ) ≤ (Q:ℤ)^3 := by
    exact_mod_cast (Nat.mul_le_mul_right _ w).trans_eq (show Q*(Q*Q)=Q^3 by ring)
  apply (pow_le_pow_left₀ (by positivity) z 4).trans
  rw [←pow_mul,show 3*4=4*3 by decide,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (e i u X h) _

def penalty (C : ℤ) (H r : ℕ) := 64*C*((H^r:ℕ):ℤ)^5

theorem penalty_ge (c : 0 < C) (hp : 0 < M) : C ≤ penalty C M r := by
  have b : 1 ≤ ((M^r:ℕ):ℤ) := by exact_mod_cast (show 1 ≤ M^r from Nat.pow_pos hp)
  exact (show C ≤ 64*C by omega).trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ b))

theorem large_hit {J N : ℕ} (qp : 0 < Q)
    (l : Q ≤ 2*N) (y : penalty C M J < (Q:ℤ))
    (h : (N:ℤ)^4 ≤ 2*C*((M^J:ℕ):ℤ)^5*(1+sz X)) :
    (Q:ℤ)^4 ≤ penalty C M J*sz X := by
  have eq : (Q:ℤ)^4 ≤ 16*(N:ℤ)^4 := by
    have s : (Q:ℤ) ≤ 2*N := by exact_mod_cast l
    exact (pow_le_pow_left₀ (by positivity) s 4).trans_eq (by ring)
  have t := eq.trans (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 16))
  have u : 2*(Q:ℤ)^4 ≤ penalty C M J * (1+sz X) :=
    (mul_le_mul_of_nonneg_left t (by decide : (0:ℤ) ≤ 2)).trans_eq
      (by unfold penalty;ring)
  have e : (Q:ℤ) ≤ (Q:ℤ)^4 := by exact_mod_cast Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) Q
  have s := lt_of_lt_of_le y e
  linarith only [u,s]

theorem scaled (h : Frame M m k tP) (c : 0 < C)
    (rows : ∀ i < m, Row n (R i)) (t : ∀ i < m, Test n C M Q (R i) (F i))
    (e : k+1=r*5) (ap : 0 < a) (ac : M.Coprime a)
    (s : a ≤ Q) (f : Q ≤ (2^(Nat.log 2 (Q/a)))^r)
    (y : penalty C (overhead (m*k) tP) r < (Q:ℤ)) :
    ∃ g : ℕ, M.Coprime (a*g) ∧ 0 < a*g ∧ Q ≤ 2*overhead (m*k) tP*(a*g) ∧
      a*g ≤ Q ∧ (∃ j : ℕ, g ∣ overhead (m*k) tP^j) ∧
      Difficult n (penalty C (overhead (m*k) tP) r) R m Q (a*g) := by
  let L := Nat.log 2 (Q/a)
  have b : 0 < Q/a := Nat.div_pos s ap
  have l : a*2^L ≤ Q := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le ap).mp (Nat.pow_log_le_self 2 b.ne')
  have u : Q ≤ 2*(a*2^L) := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q/a)
    rw [pow_succ, Nat.div_lt_iff_lt_mul ap] at t
    exact t.le.trans_eq (by unfold L;ring)
  obtain ⟨g,co,gp,w,z,j,r⟩ := escape h c rows t e ap ac l u (l.trans f)
  refine ⟨g,ac.mul_right co,Nat.mul_pos ap gp,?_,(Nat.mul_le_mul_left a z).trans l,j,?_⟩
  · exact u.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a w)).trans_eq (by ring))
  intro i d X hit
  exact large_hit (ap.trans_le s) u y (r i d X hit)

#print axioms scaled
#print axioms Difficult.critical


end Port

end
end ThreeCubesResearch.HA
