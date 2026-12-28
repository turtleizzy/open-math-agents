import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Balancing by the unit a-θ in ℤ[θ] for θ³=a³-1. -/

namespace ThreeCubesResearch.Dec27GE.Small

def N {R : Type*} [CommRing R] (a x y z : R) :=
  x^3+(a^3-1)*y^3+(a^3-1)^2*z^3-3*(a^3-1)*x*y*z

def A (t x y z : ℝ) := x+t*y+t^2*z
def B (t x y z : ℝ) := 2*x-t*y-t^2*z
def L (t y z : ℝ) := t*y-t^2*z
def U (a t : ℝ) := a^2+a*t+t^2

theorem root (a : ℝ) (ha : 5 ≤ a) :
    ∃ t : ℝ, a-1<t ∧ t<a ∧ t^3=a^3-1 := by
  have hl : (a-1)^3 < a^3-1 := by nlinarith
  have hh : a^3-1<a^3 := by linarith
  have hc : Continuous (fun t : ℝ => t^3) := by fun_prop
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := intermediate_value_Icc (show a-1≤a by linarith)
    hc.continuousOn (show a^3-1 ∈ Set.Icc ((a-1)^3) (a^3) from ⟨hl.le,hh.le⟩)
  exact ⟨t, lt_of_le_of_ne h₁ (by intro e; rw [e] at hl; exact hl.ne ht),
    lt_of_le_of_ne h₂ (by intro e; change t^3=a^3-1 at ht; rw [e] at ht; exact hh.ne ht.symm),ht⟩

theorem norm (a t x y z : ℝ) (ht : t^3=a^3-1) :
    4*N a x y z=A t x y z*((B t x y z)^2+3*(L t y z)^2) := by
  unfold N A B L
  rw [←ht]
  ring

theorem bounds (a t : ℝ) (ha : 5≤a) (hl : a-1<t) (hh : t<a) :
    1<U a t ∧ U a t < 3*a^2 := by
  unfold U
  constructor <;> nlinarith

theorem recip (a t : ℝ) (ht : t^3=a^3-1) : U a t*(a-t)=1 := by
  unfold U
  linear_combination -ht

def Value (a m : ℤ) (t r : ℝ) : Prop :=
  ∃ x y z : ℤ, N a x y z=m ∧ A t x y z=r

variable {a m : ℤ} {t r : ℝ} (ht : t^3=(a:ℝ)^3-1)

include ht in
theorem enlarge (h : Value a m t r) : Value a m t (U a t*r) := by
  obtain ⟨x,y,z,hN,rfl⟩ := h
  refine ⟨a^2*x+(a^3-1)*(y+a*z),a*x+a^2*y+(a^3-1)*z,x+a*y+a^2*z,?_,?_⟩
  · rw [←hN]
    unfold N
    ring
  · unfold A U
    push_cast
    linear_combination (-(y:ℝ)-(a:ℝ)*z-t*z)*ht

include ht in
theorem shrink (h : Value a m t r) : Value a m t (((a:ℝ)-t)*r) := by
  obtain ⟨x,y,z,hN,rfl⟩ := h
  refine ⟨a*x-(a^3-1)*z,a*y-x,a*z-y,?_,?_⟩
  · rw [←hN]
    unfold N
    ring
  · unfold A
    push_cast
    linear_combination (z:ℝ)*ht

include ht in
theorem power (h : Value a m t r) (n : ℤ) : Value a m t (U a t^n*r) := by
  have hu : U a t≠0 := left_ne_zero_of_mul_eq_one (recip a t ht)
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    rw [zpow_add₀ hu,zpow_one,mul_comm _ (U a t),mul_assoc]
    exact enlarge ht ih
  | pred n ih =>
    have hi : (U a t)⁻¹=(a:ℝ)-t := inv_eq_of_mul_eq_one_right (recip a t ht)
    rw [sub_eq_add_neg,zpow_add₀ hu,zpow_neg_one,hi,mul_comm _ ((a:ℝ)-t),mul_assoc]
    exact shrink ht ih

include ht in
theorem balance (ha : 5≤(a:ℝ)) (hl : (a:ℝ)-1<t) (hh : t<a)
    (hr : 0<r) (h : Value a m t r) :
    ∃ x y z : ℤ, N a x y z=m ∧
      (a:ℝ)-4≤a*A t x y z ∧ A t x y z<3*a*((a:ℝ)-4) := by
  obtain ⟨hu,hu'⟩ := bounds a t ha hl hh
  have ha' : 0<(a:ℝ) := by linarith
  have ha4 : 0<(a:ℝ)-4 := by linarith
  obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (div_pos (mul_pos ha' hr) ha4) hu
  have uh : 0<U a t := by linarith
  have hn : 0<U a t^n := zpow_pos uh _
  rw [zpow_add₀ uh.ne',zpow_one] at h₂
  obtain ⟨x,y,z,hN,he⟩ := power ht h (-n)
  refine ⟨x,y,z,hN,?_⟩
  rw [he,zpow_neg,← div_eq_inv_mul]
  constructor
  · rw [←mul_div_assoc]
    exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using (le_div_iff₀ ha4).mp h₁)
  · apply (div_lt_iff₀ hn).mpr
    apply lt_of_mul_lt_mul_left _ ha'.le
    refine lt_trans ((div_lt_iff₀ ha4).mp h₂) ?_
    have e := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu' hn) ha4
    linarith

#print axioms root
#print axioms norm
#print axioms bounds
#print axioms recip
#print axioms enlarge
#print axioms shrink
#print axioms power
#print axioms balance
end ThreeCubesResearch.Dec27GE.Small
