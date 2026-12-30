import Dec30QCRotorBand

/-! When both phases are special, the backward phase has zero real component. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


omit ρ in
theorem cubic_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : a ≤ b+c) :
    a^3 ≤ 8*(b^3+c^3) := by
  rcases le_total b c with l | l
  · have := pow_le_pow_left₀ ha (show a ≤ 2*c by linarith) 3
    nlinarith [pow_nonneg hb 3]
  · have := pow_le_pow_left₀ ha (show a ≤ 2*b by linarith) 3
    nlinarith [pow_nonneg hc 3]

omit ρ in
theorem Match.smul {C r : ℝ} {u v : T} (h : Match C r u v) (hm : 0 < m) :
    Match ((m:ℝ)^3*C) r (m • u) (m • v) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd.trans ?_,?_⟩
  · have hp : 0 ≤ C := le_trans (by positivity) hd
    apply le_mul_of_one_le_left hp
    exact one_le_pow₀ (by exact_mod_cast hm)
  · rw [smul_comm d m, ← smul_sub, mul_assoc]
    have bd : ‖m • (u-d • v)‖^3 ≤ ((m:ℝ) * ‖u-d • v‖)^3 :=
      pow_le_pow_left₀ (norm_nonneg _) norm_nsmul_le _
    rw [mul_pow] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem Test.smul {C : ℝ} (h : Test P C x y) (hm : 0 < m) :
    Test P ((m:ℝ)^3*C) (m • x) (m • y) := fun g => (h g).smul hm

theorem Test.waves {C u v : ℝ} (h : Test P C (wave P u) (wave P v)) : u = 0 := by
  apply wave_decay P (C:=8*(C+|v|^3*C))
  intro g
  obtain ⟨d,hd,he⟩ := h g
  let r := Real.exp (P.w g)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have bound : ‖d • wave P v g‖^3 ≤ |v|^3*C*r := by
    have b1 : ‖d • wave P v g‖ ≤ |(d:ℝ)| * (|v| *r) := by
      rw [wave, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      simpa [abs_mul, abs_of_nonneg hr] using circle_bound ((d:ℝ) * (v*r))
    refine (pow_le_pow_left₀ (norm_nonneg _) b1 3).trans ?_
    rw [show (|(d:ℝ)| *(|v| *r))^3 = |v|^3*(|(d:ℝ)|^3*r^2)*r by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hr
  apply (cubic_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_le_norm_sub_add _ (d • wave P v g))).trans
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add he bound) (by norm_num)

theorem Test.real {C : ℝ} (h : Test P C x y) (sx : Special P x) (sy : Special P y) :
    Killed x := by
  obtain ⟨m,hm,u,eu⟩ := sx
  obtain ⟨n,hn,v,ev⟩ := sy
  have hh := h.smul (Nat.mul_pos hm hn)
  rw [mul_comm m n, mul_smul n m x,mul_smul n m y,smul_comm n m y,eu,ev,wave_nsmul,wave_nsmul] at hh
  have e := hh.waves
  exact ⟨n*m,Nat.mul_pos hn hm,by rw [mul_smul,eu,wave_nsmul,e]; ext; simp [wave]⟩

#print axioms Test.real

end
end Rotor

end ThreeCubesResearch.QC
