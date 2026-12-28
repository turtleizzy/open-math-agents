import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A norm obstruction. All assertions below concern the special order
ℤ[θ], θ³−54θ+270 = 0, associated with the first plane at level ten. -/

namespace ThreeCubesResearch.Dec27GE.Ten

def N {R : Type*} [CommRing R] (x y z : R) :=
  x^3 + 108*x^2*z + 2916*x*z^2 - 54*x*y^2 + 810*x*y*z +
    14580*y*z^2 - 270*y^3 + 72900*z^3

def T (t : ℝ) := t^3 - 54*t + 270
def A (t x y z : ℝ) := x+t*y+t^2*z
def B (t x y z : ℝ) := 2*x-t*y+(108-t^2)*z
def D (t y z : ℝ) := y-t*z
def W (t : ℝ) := 3*t^2-216
def U (t : ℝ) := 1477-457*t+50*t^2
def E (t : ℝ) := -17-11*t-t^2

theorem real_root : ∃ t : ℝ, -46/5 ≤ t ∧ t ≤ -9 ∧ T t = 0 := by
  have hc : Continuous T := by unfold T; fun_prop
  obtain ⟨t, ⟨h₁,h₂⟩, ht⟩ :=
    intermediate_value_Icc (show (-46/5 : ℝ) ≤ -9 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc (T (-46/5)) (T (-9)) by
        constructor <;> norm_num [T])
  exact ⟨t,h₁,h₂,ht⟩

theorem norm_identity (t x y z : ℝ) (ht : T t = 0) :
    4*N x y z = A t x y z * ((B t x y z)^2 + W t * (D t y z)^2) := by
  unfold T at ht
  unfold N A B W D
  linear_combination 4*(-t^3*z^3+54*t*z^3+3*x*y*z-y^3+54*y*z^2+270*z^3)*ht

theorem recip (t : ℝ) (ht : T t = 0) : U t * E t = 1 := by
  unfold T at ht
  unfold U E
  linear_combination (-50*t-93)*ht

theorem bounds (t : ℝ) (hl : -46/5 ≤ t) (hh : t ≤ -9) :
    1 < U t ∧ U t < 10000 ∧ 27 ≤ W t := by
  have h1 : 81 ≤ t^2 := by nlinarith
  have h2 : t^2 ≤ 2116/25 := by nlinarith
  unfold U W
  constructor
  · linarith
  constructor <;> linarith

def Value (t r : ℝ) : Prop :=
    ∃ x y z : ℤ, N x y z = 10 ∧ A t x y z = r

theorem enlarge {t r : ℝ} (ht : T t = 0) (h : Value t r) :
    Value t (U t * r) := by
  obtain ⟨x,y,z,hN,rfl⟩ := h
  refine ⟨1477*x-13500*y+123390*z, -457*x+4177*y-38178*z, 50*x-457*y+4177*z, ?_, ?_⟩
  · rw [← hN]
    unfold N
    ring
  · unfold T at ht
    unfold A U
    push_cast
    linear_combination (-50*t*z-50*y+457*z)*ht

theorem shrink {t r : ℝ} (ht : T t = 0) (h : Value t r) :
    Value t (E t * r) := by
  obtain ⟨x,y,z,hN,rfl⟩ := h
  refine ⟨-17*x+270*y+2970*z, -11*x-71*y-324*z, -x-11*y-71*z, ?_, ?_⟩
  · rw [← hN]
    unfold N
    ring
  · unfold T at ht
    unfold A E
    push_cast
    linear_combination (t*z+y+11*z)*ht

theorem power {t r : ℝ} (ht : T t = 0) (h : Value t r) (n : ℤ) :
    Value t (U t ^ n * r) := by
  have hu : U t ≠ 0 := left_ne_zero_of_mul_eq_one (recip t ht)
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    rw [zpow_add₀ hu, zpow_one, mul_comm _ (U t), mul_assoc]
    exact enlarge ht ih
  | pred n ih =>
    have hi : (U t)⁻¹ = E t := inv_eq_of_mul_eq_one_right (recip t ht)
    rw [sub_eq_add_neg, zpow_add₀ hu, zpow_neg_one, hi, mul_comm _ (E t), mul_assoc]
    exact shrink ht ih

theorem balance {t r : ℝ} (ht : T t = 0) (hu : 1 < U t)
    (hu' : U t < 10000) (hr : 0 < r) (h : Value t r) :
    ∃ x y z : ℤ, N x y z = 10 ∧ 1/200 ≤ A t x y z ∧ A t x y z < 50 := by
  obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (show 0 < 200*r by linarith) hu
  have uh : 0 < U t := by linarith
  have hn : 0 < U t^n := zpow_pos uh _
  rw [zpow_add₀ uh.ne', zpow_one] at h₂
  obtain ⟨x,y,z,hN,he⟩ := power ht h (-n)
  refine ⟨x,y,z,hN,?_⟩
  rw [he, zpow_neg, ← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ hn).mpr
    linarith
  · apply (div_lt_iff₀ hn).mpr
    nlinarith

#print axioms real_root
#print axioms norm_identity
#print axioms recip
#print axioms bounds
#print axioms enlarge
#print axioms shrink
#print axioms power
#print axioms balance

end ThreeCubesResearch.Dec27GE.Ten
