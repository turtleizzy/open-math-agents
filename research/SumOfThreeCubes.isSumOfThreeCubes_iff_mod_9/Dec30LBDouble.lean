import Dec30LBCost

/-! Balancing the two new factors of the modulus. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def Two (P : ℕ → Vec) (D q : ℕ) : Prop :=
  ∃ W V, along P q W ∧ along P q V ∧ tight D q W ∧ tight D q V ∧ cross W V ≠ 0

def Test (N H : ℕ) : Prop :=
  ∀ x y : ℤ, PairUnit N x y → ∃ b : ℕ, b ∣ N ∧ 0 < b ∧ ∃ g u v : ℤ,
    (b:ℤ) ∣ u-g*x ∧ (b:ℤ) ∣ v-g*y ∧ (u ≠ 0 ∨ v ≠ 0) ∧
    (H:ℤ)*u^2 < b ∧ (H:ℤ)*v^2 < b

theorem balance (h : 1 < s) (l : b ∣ N) (p : 0 < b) (z : 0 < N) :
    ∃ d : ℕ, 0 < d ∧ d ∣ s^N ∧ d^2 ≤ b ∧ b ≤ s^2*d^2 := by
  let j := Nat.log (s^2) b
  have t : (s^2)^j=(s^j)^2 := by rw [←pow_mul,←pow_mul,mul_comm]
  have g : (s^j)^2 ≤ b := by rw [←t];exact Nat.pow_log_le_self (s^2) p.ne'
  have e : j ≤ N := (Nat.log_le_self _ _).trans (Nat.le_of_dvd z l)
  have sp : 0 < s := by omega
  refine ⟨s^j,by positivity,Nat.pow_dvd_pow s e,g,?_⟩
  have u : b < (s^2)^(j+1) :=
    Nat.lt_pow_succ_log_self (h.trans_le (Nat.le_self_pow (by decide) _)) _
  rw [pow_succ',t] at u
  exact u.le

theorem shrink (h : tight (27*D) q W) : tight D q W := by
  unfold tight at *
  apply lt_of_le_of_lt _ h
  exact mul_le_mul_of_nonneg_right (by omega) (pow_nonneg (sz_nonneg _) _)

theorem lift_len (h : 0 < q) (bp : 0 < b) (a0 : 0 < factor D s C)
    (dp : d^2 ≤ b) (dl : b ≤ s^2*d^2)
    (small : (factor D s r:ℤ)*sz W^3 < (r:ℤ)*q^2)
    (u : sz U^3 ≤ (C:ℤ)*q^2) (v : sz V^3 ≤ (C:ℤ)*q^2)
    (i : (factor D s C:ℤ)*x^2 < b) (j : (factor D s C:ℤ)*y^2 < b)
    (g a : ℤ) :
    tight D (q*b*d) (lifted W U V d (liftCoef b d g a) x y) := by
  have e : 0 < (b:ℤ) := by positivity
  have z : |liftCoef b d g a| ≤ (b:ℤ) := by
    unfold liftCoef
    rw [abs_of_nonneg (Int.emod_nonneg _ e.ne')]
    exact (Int.emod_lt_of_pos _ e).le
  exact budget_add (budget_w small bp dl z)
    (budget_pair u dl dp i a0 h) (budget_pair v dl dp j a0 h)

#print axioms balance
#print axioms lift_len

end
end ThreeCubesResearch.LB
