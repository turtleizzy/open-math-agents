import Dec30QCRotorClose

/-! Choose centered integer representatives of the approximately torsion phase. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


omit ρ in
theorem centered [NeZero m] {H : ℕ} (hp : 0 < H) (a : ZMod m)
    (h : ‖ZMod.toAddCircle a‖ < 1/(H:ℝ)) :
    ∃ k : ℤ, (k : ZMod m) = a ∧ (H:ℤ)*|k| < (m:ℤ) := by
  let r := round ((a.val:ℝ)/m)
  refine ⟨a.val-r*m,by simp,?_⟩
  have pm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [ZMod.toAddCircle_apply,UnitAddCircle.norm_eq] at h
  change |(a.val:ℝ)/m-r| < _ at h
  rw [show (a.val:ℝ)/m-r = (a.val-r*m)/m by field_simp, abs_div,abs_of_pos pm] at h
  have d := (div_lt_div_iff₀ pm (by positivity)).mp h
  rw [mul_comm,one_mul] at d
  exact_mod_cast d

theorem ch_centered [NeZero m] {H : ℕ} (hp : 0 < H) (h : Free P m)
    {c : V} {w : ℤ} (hz : ‖k • ch h w (-up c)‖ < 1/(H:ℝ)) :
    ∃ a : ℤ, (m:ℤ) ∣ k*w-P.prod c*a ∧ (H:ℤ)*|a| < (m:ℤ) := by
  rw [ch,← map_nsmul,nsmul_eq_mul] at hz
  obtain ⟨a,ha,hb⟩ := centered hp _ hz
  refine ⟨a,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_,hb⟩
  push_cast
  rw [ha,amp_neg,← amp_up h c]
  let u := amp h (up c)
  change (k:ZMod m)*w-u*(k*((↑(u⁻¹):ZMod m)*w))=0
  rw [mul_left_comm (u:ZMod m), ← mul_assoc (u:ZMod m), Units.mul_inv, one_mul, sub_self]

def Small (m H : ℕ) (w : ℤ) (G : ℕ) : Prop :=
  ∃ a : ℤ, (m:ℤ) ∣ w - G*a ∧ (H:ℤ)*|a| < (m:ℤ)

theorem Input.small (P : Base) (C : ℤ) (M H : ℕ) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hH : 0 < H) : ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ,
    ∀ {Y : ℕ} {w z : ℤ}, Input P C Y w z → Free P (Y^4) → 0 < Y → ∀ c : V,
      (∀ i, N ≤ c i) → Y ≤ P.prod c → P.prod c ≤ M*Y →
      Small (Y^4) H (m*w) (P.prod c) := by
  obtain ⟨m,hm,N,hn⟩ := Input.close P C M (ε:=1/(H:ℝ)) (by positivity) hC hM
  refine ⟨m,hm,N,?_⟩
  intro Y w z f h hY c hc lo hi
  let _ : NeZero (Y^4 : ℕ) := ⟨by positivity⟩
  exact ch_centered hH h (hn f h hY c hc lo hi)

#print axioms Input.small

end
end Rotor

end ThreeCubesResearch.QC
