import Dec30HAPortCenter

/-! At denominator part Q squared and coprime part comparable with Q, the tag is locked at the critical exponent. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


variable {F : Vec → ℤ} {H N : ℕ}

def small (C : ℤ) (H N : ℕ) (X : Vec) := 2*C*(H:ℤ)^5*(1+sz X) < (N:ℤ)^4

theorem Test.lock (t : Test n C M Q T F) (c : 0 < C) (hp : 0 < H)
    (gp : 0 < g) (co : M.Coprime g) (l : N ≤ Q) (r : N ≤ H*g)
    (u : Hit n T (g*(Q*Q)) X) (v : Hit n T (g*(Q*Q)) Y)
    (a : small C H N X) (b : small C H N Y) : F X = F Y := by
  by_contra ne
  have w := t.gap g gp co X Y u v ne
  have j : N ≤ H*min g Q := by
    rcases min_choice g Q with d|d <;> rw [d]
    · exact r
    exact l.trans (Nat.le_mul_of_pos_left _ hp)
  have s : (N:ℤ)^4 ≤ (H:ℤ)^2 * ((min g Q:ℕ)*((g*(Q*Q):ℕ):ℤ)) := by
    have m : N^4 ≤ H^2 * (min g Q * (g*(Q*Q))) := by
      rw [show N^4=N*(N*(N*N)) by ring]
      exact (Nat.mul_le_mul j (Nat.mul_le_mul r (Nat.mul_le_mul l l))).trans_eq (by ring)
    exact_mod_cast m
  have bound := s.trans (mul_le_mul_of_nonneg_left w (by positivity))
  have e : (H:ℤ)^2 ≤ (H:ℤ)^5 := pow_le_pow_right₀ (by omega) (by decide)
  have y := bound.trans (mul_le_mul_of_nonneg_right e
    (mul_nonneg c.le (add_nonneg (sz_nonneg X) (sz_nonneg Y))))
  unfold small at a b
  linarith only [a,b,y,show 0 ≤ C*(H:ℤ)^5 by positivity]

theorem Test.limit (t : Test n C M Q T F) (c : 0 < C) (np : 0 < N)
    (gp : 0 < g) (co : M.Coprime g) (r : Q ≤ 2*N)
    (u : Hit n T (g*(Q*Q)) X) (a : small C H N X) :
    F X ≠ 0 ∧ (H:ℤ)^5*|F X| < (N:ℤ)^5 := by
  obtain ⟨ne,_,e⟩ := t.tag g gp co X u
  have q : (Q:ℤ) ≤ 2*N := by exact_mod_cast r
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q c.le)
    (by have := sz_nonneg X;omega : (0:ℤ) ≤ 1+sz X)
  refine ⟨ne,(mul_le_mul_of_nonneg_left (e.trans h) (by positivity : (0:ℤ) ≤ H^5)).trans_lt ?_⟩
  unfold small at a
  rw [show (H:ℤ)^5*(C*(2*N)*(1+sz X))=
    2*C*(H:ℤ)^5*(1+sz X)*(N:ℤ) by ring,pow_succ (N:ℤ) 4]
  exact mul_lt_mul_of_pos_right a (by positivity)

#print axioms Test.lock
#print axioms Test.limit


end Port

end
end ThreeCubesResearch.HA
