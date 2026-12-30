import Dec30QCRotorWave

/-! Torsion characters have a common period in all the prime directions. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def Period (k : ℕ) (x : X) : Prop := ∀ a : G, sh (k • a) x = x

theorem fixed_all (h : ∀ i, sh (ax i k) x = x) : Period k x := by
  have hi : ∀ i n, sh (k • ax i n) x = x := by
    intro i n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [ax_add,smul_add,← sh_sh,ax_smul k _ 1,mul_one,h,ih]
    | pred n ih =>
      rw [sub_eq_add_neg, ax_add,smul_add,← sh_sh,ax_neg i 1,smul_neg,ax_smul k _ 1,mul_one]
      have H := congrArg (sh (-ax i k)) (h i)
      rw [sh_sh,neg_add_cancel,sh_zero] at H
      rw [← H,ih]
  intro a
  rw [← sum_ax a,Finset.smul_sum]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s he ih => rw [Finset.sum_insert he,← sh_sh,ih,hi]

theorem Law.period (hx : Law P x) (hm : 0 < m) (hx0 : m • x = 0) :
    ∃ k : ℕ, 0 < k ∧ Period k x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : ∃ i, P.p i ∣ m
    · obtain ⟨i,n,e⟩ := h
      have hp := (P.prime i).one_lt
      have hn : 0 < n := by by_contra! q; rw [Nat.eq_zero_of_le_zero q,mul_zero] at e; omega
      have hnm : n < m := by rw [e]; nlinarith
      apply ih n hnm hn
      ext a
      have ee := congrFun hx0 (a - Rotor.ax i 1)
      have q := hx (a - Rotor.ax i 1) i
      rw [sub_add_cancel] at q
      rw [Pi.smul_apply, Pi.zero_apply, q, ← mul_smul,mul_comm,← e]
      exact ee
    push Not at h
    refine ⟨m.totient,Nat.totient_pos.mpr hm, fixed_all fun i => ?_⟩
    ext a
    rw [sh,hx.ax]
    have cop := ((P.prime i).coprime_iff_not_dvd).mpr (h i)
    have ge : 1 ≤ P.p i ^ m.totient := pow_pos (P.prime i).pos _
    have dvd := (Nat.modEq_iff_dvd' ge).mp (Nat.ModEq.pow_totient cop).symm
    have hh : m • x a = 0 := congrFun hx0 a
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hh).trans dvd)
    conv_lhs => rw [← Nat.sub_add_cancel ge]
    rw [add_smul,hz,zero_add,one_smul]

theorem Period.mul (h : Period k x) (m : ℕ) : Period (k*m) x := by
  intro a
  rw [mul_smul]
  exact h _

theorem Special.form (hx : Law P x) (s : Special P x) :
    ∃ t : ℝ, ∃ y : X, x = wave P t + y ∧ Law P y ∧ ∃ m : ℕ, 0 < m ∧ m • y = 0 := by
  obtain ⟨m,hm,r,e⟩ := s
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨r/m,x-wave P (r/m),by abel,hx.sub (wave_law _ _),m,hm,?_⟩
  rw [smul_sub,e,wave_nsmul,mul_div_cancel₀ _ hp,sub_self]

#print axioms Law.period
#print axioms Special.form

end
end Rotor

end ThreeCubesResearch.QC
