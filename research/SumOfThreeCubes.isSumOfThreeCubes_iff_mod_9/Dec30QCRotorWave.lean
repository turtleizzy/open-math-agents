import Dec30QCRotorBlow

/-! Special characters and their shifts. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem wave_nsmul (P : Base) (m : ℕ) (r : ℝ) :
    m • wave P r = wave P (m*r) := by
  ext g
  simp only [Pi.smul_apply,wave,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_assoc]

theorem wave_sub (P : Base) (r s : ℝ) : wave P r - wave P s = wave P (r-s) := by
  ext g
  simp [wave, sub_mul]

theorem wave_add (P : Base) (r s : ℝ) : wave P r + wave P s = wave P (r+s) := by
  ext g
  simp [wave, add_mul]

theorem wave_neg (P : Base) (r : ℝ) : -wave P r = wave P (-r) := by
  ext g
  simp [wave]

theorem Special.shift (hx : Special P x) (a : G) : Special P (sh a x) := by
  obtain ⟨m,hm,r,hr⟩ := hx
  refine ⟨m,hm,r*Real.exp (P.w a),?_⟩
  rw [← sh_nsmul,hr,sh_wave]

theorem Special.add_wave (hx : Special P x) (r : ℝ) : Special P (x + wave P r) := by
  obtain ⟨m,hm,t,ht⟩ := hx
  refine ⟨m,hm,t+m*r,?_⟩
  rw [smul_add,ht,wave_nsmul,wave_add]

variable {r : ℝ}

theorem Special.of_sub (hx : Special P x) (e : y - x = wave P r) : Special P y := by
  rw [sub_eq_iff_eq_add.mp e, add_comm]
  exact hx.add_wave r

theorem Special.of_shift (hx : Special P (sh a x)) : Special P x := by
  simpa using hx.shift (-a)

theorem Law.ratio (hx : Law P x) (h : a ≠ 0) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧ u • sh a x = v • x := by
  obtain ⟨u,v,eq⟩ := split a 0
  rw [zero_add] at eq
  refine ⟨P.prod u,P.prod v,P.prod_pos _,P.prod_pos _,?_,?_⟩
  · intro e
    rw [P.prodinj e] at eq
    exact h (add_right_cancel (eq.trans (zero_add _).symm))
  · ext b
    simp only [Pi.smul_apply,sh,← hx.up,add_assoc,eq]

theorem Law.of_diff (hx : Law P x) (h : a ≠ 0)
    (e : sh a x - x = wave P r) : Special P x := by
  obtain ⟨u,v,_,_,ne,eq⟩ := hx.ratio h
  have d := congrArg (u • ·) e
  rw [smul_sub,eq,wave_nsmul] at d
  rcases lt_or_gt_of_ne ne with l | l
  · refine ⟨v-u,by omega,u*r,?_⟩
    rw [← d, eq_sub_iff_add_eq, ← add_smul,Nat.sub_add_cancel l.le]
  · refine ⟨u-v,by omega,-(u*r),?_⟩
    rw [← wave_neg,← d,neg_sub,eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel l.le]

theorem Law.moving (hx : Law P x) (hn : ¬ Special P x) (h : a ≠ b) (r : ℝ) :
    sh a x - sh b x ≠ wave P r := by
  intro e
  apply hn
  have e' := congrArg (sh (-b)) e
  rw [sh_sub,sh_sh,sh_sh,neg_add_cancel,sh_zero,sh_wave,add_comm (-b),← sub_eq_add_neg] at e'
  exact hx.of_diff (sub_ne_zero.mpr h) e'

#print axioms Law.moving

end
end Rotor

end ThreeCubesResearch.QC
