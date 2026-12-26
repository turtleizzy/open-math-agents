import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite group calculations in simultaneous chains on Fermat slices. -/
namespace ThreeCubesResearch.Dec26Endpoint63Local

section Group

variable {G : Type*} [AddCommGroup G] {P Q T : G}

/-- The point in the shallower layer controls the exact sum depth. -/
theorem depth (B C : AddSubgroup G) (hCB : C ≤ B)
    (a b : ℕ) (hP : P ∈ C) (hQ : b • Q ∈ B) (hne : b • Q ∉ C) :
    a • P + b • Q ∈ B ∧ a • P + b • Q ∉ C := by
  have ha : a • P ∈ C := C.nsmul_mem hP a
  refine ⟨B.add_mem (hCB ha) hQ, ?_⟩
  intro h
  exact hne (by simpa using C.sub_mem h ha)

/-- The formal subgroup need not come from good reduction. -/
theorem on_off (U : AddSubgroup G) {d : ℕ} (hQ : Q ∈ U)
    (ht : ∀ a : ℕ, a • T ∈ U ↔ d ∣ a)
    (a b : ℕ) :
    (a • T + b • Q ∈ U ↔ d ∣ a) ∧
    (d ∣ a → d • T = 0 → a • T+b • Q = b • Q) := by
  constructor
  · rw [←ht]
    have hb : b • Q ∈ U := U.nsmul_mem hQ b
    exact ⟨fun h => by simpa using U.sub_mem h hb, fun h => U.add_mem h hb⟩
  · rintro ⟨k,rfl⟩ hT
    rw [Nat.mul_comm,mul_smul,hT,smul_zero,zero_add]

theorem translated_on_off (U : AddSubgroup G) {d : ℕ} (hQ : Q ∈ U)
    (ht : ∀ a : ℕ, a • T ∈ U ↔ d ∣ a)
    (a b : ℕ) :
    (a • T + b • (T + Q) ∈ U ↔ d ∣ a+b) ∧
    (d ∣ a+b → d • T = 0 → a • T+b • (T+Q) = b • Q) := by
  rw [smul_add, ←add_assoc, ←add_smul]
  exact on_off U hQ ht (a+b) b

theorem two_order (U : AddSubgroup G) (hT : T ∉ U) (h2 : (2:ℕ) • T = 0)
    (a : ℕ) : a • T ∈ U ↔ 2 ∣ a := by
  rcases Nat.even_or_odd a with he|⟨k,rfl⟩
  · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
    rw [hk, Nat.mul_comm, mul_smul, h2, smul_zero]
    exact iff_of_true U.zero_mem ⟨k,Nat.mul_comm _ _⟩
  · rw [add_smul,one_smul,Nat.mul_comm 2 k,mul_smul,h2,smul_zero,zero_add]
    exact iff_of_false hT (by omega)

theorem three_order (U : AddSubgroup G) (hT : T ∉ U) (h3 : (3:ℕ) • T = 0)
    (a : ℕ) : a • T ∈ U ↔ 3 ∣ a := by
  have e : a • T = (a % 3) • T := by
    conv => lhs; rw [←Nat.mod_add_div a 3]
    rw [add_smul,Nat.mul_comm 3 _,mul_smul,h3,smul_zero,add_zero]
  rw [e,Nat.dvd_iff_mod_eq_zero]
  have h2 : (2:ℕ) • T ∉ U := by
    intro h
    have h' : (2:ℕ) • T + T = 0 := by
      rw [← succ_nsmul]
      exact h3
    exact hT (by simpa using U.sub_mem (show (2:ℕ) • T + T ∈ U by rw [h']; exact U.zero_mem) h)
  rcases show a%3=0 ∨ a%3=1 ∨ a%3=2 from by omega with h|h|h
  · rw [h,zero_smul]
    exact iff_of_true U.zero_mem rfl
  · rw [h,one_smul]
    exact iff_of_false hT (by decide)
  · rw [h]
    exact iff_of_false h2 (by decide)

end Group

/-- At seven, once a nonzero scaling of the residual 2 is required,
all target units survive. -/
theorem seven_units :
    ∀ c : ZMod 7, c ≠ 0 → ∃ x y : ZMod 7, y≠0 ∧ x^3+2*y^3=c := by decide +kernel

theorem hasse_bound (p h : ℤ) (hp : 13 ≤ p)
    (hH : (h-p-1)^2 ≤ 4*p) : 6 < h := by
  by_contra! hh
  nlinarith only [hH, mul_nonneg (show 0 ≤ 6-h by omega)
    (show 0 ≤ 2*p-4-h by omega), mul_nonneg (show 0 ≤ p-13 by omega)
      (show 0 ≤ p-1 by omega)]

theorem hard_form (A c t j : ℤ) (hA : A+1=3*c) :
    (j+3*t)^3+A*j^3=3*(9*t^3+9*t^2*j+3*t*j^2+c*j^3) := by
  rw [show A=3*c-1 by omega]
  ring

theorem three_lift_identity (c t j : ℤ) :
    9*t^3+9*t^2*j+3*t*j^2+c*j^3 =
      c*j^3+3*(3*t^3+3*t^2*j+t*j^2) := by ring

theorem hard_mod_nine :
    ∀ A : ZMod 9, A = 2 → ∀ v : ZMod 9, A ≠ v^3 := by decide +kernel

end ThreeCubesResearch.Dec26Endpoint63Local

#print axioms ThreeCubesResearch.Dec26Endpoint63Local.depth
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.on_off
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.translated_on_off
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.two_order
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.three_order
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.seven_units
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.hasse_bound
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.hard_form
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.three_lift_identity
#print axioms ThreeCubesResearch.Dec26Endpoint63Local.hard_mod_nine
