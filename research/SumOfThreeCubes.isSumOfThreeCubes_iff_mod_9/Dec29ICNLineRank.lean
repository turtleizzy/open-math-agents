import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-! A mod-three component character detects two independent rational classes. -/

namespace ThreeCubesResearch.ICN.Line

variable {G : Type*} [AddCommGroup G] {A B : G}

private theorem both_multiples (χ : G →+ ZMod 3)
    (ha : χ A = 0) (hb : χ B ≠ 0) (hA : ∀ X : G, (3 : ℤ) • X ≠ A)
    {a b : ℤ} (e : a • A + b • B = 0) :
    ∃ u v : ℤ, a = 3 * u ∧ b = 3 * v := by
  have h := congrArg χ e
  rw [map_add,map_zsmul,map_zsmul,ha,smul_zero,zero_add,map_zero,zsmul_eq_mul] at h
  have db : (3 : ℤ) ∣ b := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp
      ((mul_eq_zero.mp h).resolve_right hb)
  obtain ⟨v,rfl⟩ := db
  rw [mul_zsmul] at e
  rcases (show a = 3 * (a / 3) ∨ a = 1 + 3 * (a / 3) ∨
      a = -1 + 3 * (a / 3 + 1) by omega) with h | h | h
  · exact ⟨_,v,h,rfl⟩
  · rw [h,add_zsmul,one_zsmul,mul_zsmul,add_assoc,← smul_add] at e
    exfalso
    apply hA (-((a / 3) • A + v • B))
    rw [smul_neg]
    exact (eq_neg_of_add_eq_zero_left e).symm
  · rw [h,add_zsmul,neg_one_zsmul,mul_zsmul,add_assoc,← smul_add] at e
    exfalso
    exact hA _ (neg_add_eq_zero.mp e).symm

theorem independent (χ : G →+ ZMod 3)
    (ha : χ A = 0) (hb : χ B ≠ 0) (hA : ∀ X : G, (3 : ℤ) • X ≠ A)
    (ht : ∀ X : G, (3 : ℤ) • X = 0 → X = 0)
    {a b : ℤ} (e : a • A + b • B = 0) :
    a = 0 ∧ b = 0 := by
  generalize hN : a.natAbs + b.natAbs = N
  induction N using Nat.strong_induction_on generalizing a b with
  | h N ih =>
    obtain ⟨u,v,rfl,rfl⟩ := both_multiples χ ha hb hA e
    rw [mul_zsmul,mul_zsmul,← smul_add] at e
    by_cases h : u = 0 ∧ v = 0
    · simp [h.1,h.2]
    have lt : u.natAbs + v.natAbs < N := by
      rw [Int.natAbs_mul,Int.natAbs_mul] at hN
      change 3 * u.natAbs + 3 * v.natAbs = N at hN
      omega
    exact (h (ih _ lt (ht _ e) rfl)).elim

#print axioms independent

end ThreeCubesResearch.ICN.Line
