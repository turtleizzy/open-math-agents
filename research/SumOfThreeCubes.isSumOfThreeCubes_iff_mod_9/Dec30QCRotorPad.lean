import Dec30QCRotorTie

/-! Moving from one large prime power to another inside one fixed multiplicative interval. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


structure Pad (p Y L k : ℕ) : Prop where
  high : Y ≤ L*p^k
  low : ∀ j < k, L*p^j < Y

variable {M p q Y L j : ℕ} {w u : ℤ}

theorem Pad.exists (hp : 1 < p) (hL : 0 < L) (Y : ℕ) : ∃ k : ℕ, Pad p Y L k := by
  have t : ∃ k : ℕ, Y ≤ L*p^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt Y hp
    exact ⟨k,hk.le.trans (Nat.le_mul_of_pos_left _ hL)⟩
  exact ⟨Nat.find t,Nat.find_spec t,fun i h => lt_of_not_ge (Nat.find_min t h)⟩

theorem Pad.le (h : Pad p Y L k) (d : Y ≤ L*p^j) : k ≤ j :=
  le_of_not_gt fun a => (h.low j a).not_ge d

theorem Pad.cap (h : Pad p Y L k) (hp : p ≤ M) (e : L ≤ M*Y) :
    L*p^k ≤ M*Y := by
  cases k with
  | zero => simpa
  | succ k =>
    rw [pow_succ, ← mul_assoc, mul_comm M]
    exact Nat.mul_le_mul (h.low k (Nat.lt_succ_self k)).le hp

theorem Ready.link {v : ℤ} (hp : 1 < p) (_lp : p ≤ M) (lq : q ≤ M)
    (hY : 0 < Y) (hc : L*p^k ≤ M*Y) (hd : Y ≤ L*q*p^j) (hj : j ≤ k)
    (h : Ready m (M^2) w u (L*p^k))
    (g : Ready m (M^2) w v (L*q*p^j)) : u=v := by
  have e : L*p^k*q = L*q*p^j*p^(k-j) := by
    rw [mul_assoc (L*q),← pow_add,Nat.add_sub_of_le hj]
    ring
  refine h.tie g (p:=p^(k-j)) (q:=q) (by positivity) ?_
    (lq.trans (Nat.le_self_pow (by decide) _)) e
  apply Nat.le_of_mul_le_mul_left _ (hY.trans_le hd)
  rw [← e]
  exact (Nat.mul_le_mul hc lq).trans ((show M*Y*M = Y*M^2 by ring).le.trans
    (Nat.mul_le_mul_right _ hd))

theorem Ready.walk (hp : 1 < p) (lp : p ≤ M) (hq : 1 < q) (lq : q ≤ M)
    (hY : 0 < Y) (hL : 0 < L)
    (H : ∀ a b : ℕ, Y ≤ L*q^a*p^b → L*q^a*p^b ≤ M*Y →
      ∃ v : ℤ, Ready m (M^2) w v (L*q^a*p^b))
    (base : Pad p Y L k) (first : Ready m (M^2) w u (L*p^k)) :
    ∀ a : ℕ, L*q^a ≤ M*Y → ∀ b : ℕ, Pad p Y (L*q^a) b →
      Ready m (M^2) w u (L*q^a*p^b) := by
  intro a
  induction a with
  | zero =>
    simp only [pow_zero,mul_one]
    intro _ b pb
    have : b=k := le_antisymm (pb.le base.high) (base.le pb.high)
    exact this.symm ▸ first
  | succ a ih =>
    intro h b pb
    obtain ⟨d,pd⟩ := Pad.exists hp (show 0 < L*q^a by positivity) Y
    have low : L*q^a ≤ M*Y :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.le (Nat.le_succ a))).trans h
    have old := ih low d pd
    obtain ⟨v,hv⟩ := H (a+1) b pb.high (pb.cap lp h)
    have shorter : b ≤ d := pb.le (pd.high.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.le (Nat.le_succ a)))))
    have hu : u=v := by
      rw [pow_succ q a, ← mul_assoc L] at hv pb
      exact Ready.link hp lp lq hY (pd.cap lp low) pb.high shorter old hv
    exact hu.symm ▸ hv

#print axioms Ready.walk

end
end Rotor

end ThreeCubesResearch.QC
