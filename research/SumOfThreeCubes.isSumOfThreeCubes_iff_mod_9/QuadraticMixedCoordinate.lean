import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.QuadraticMixedCoordinate

def coordinate (k : ℚ) : ℚ := 1 + k - k^2
def center (k : ℚ) : ℚ := k^2-k+2
def slope (k : ℚ) : ℚ := k-1
def norm (a b : ℚ) : ℚ := a^2+3*a*b+3*b^2

theorem binary_identity (a b : ℚ) (h : norm a b ≠ 0) :
    (-3*b+3*b^3/norm a b)^3 + (a-3*b^2*(a+b)/norm a b)^3 =
      a^3-9*a*b^2-9*b^3 := by
  field_simp [h]
  unfold norm
  ring

theorem target_identity (k : ℚ) :
    (coordinate k)^3 + (center k)^3 - 9*center k*(slope k)^2 - 9*(slope k)^3 = 9*k := by
  unfold coordinate center slope
  ring

theorem quadratic_section (r k : ℚ) :
    ∃ x y : ℚ, x^3 + y^3 + (r*coordinate k)^3 = 9*r^3*k := by
  let a := center k
  let b := slope k
  have ha : 0 < a := by dsimp [a, center]; nlinarith [sq_nonneg (2*k-1)]
  have hn : norm a b ≠ 0 := by
    unfold norm
    nlinarith [sq_pos_of_pos ha, sq_nonneg (a+2*b)]
  refine ⟨r*(-3*b+3*b^3/norm a b),r*(a-3*b^2*(a+b)/norm a b), ?_⟩
  have hb := binary_identity a b hn
  have ht := target_identity k
  change (coordinate k)^3+a^3-9*a*b^2-9*b^3=9*k at ht
  rw [mul_pow,mul_pow,mul_pow]
  linear_combination r^3*(hb+ht)

private abbrev val (x : ℚ) := padicValRat 3 x

private theorem add_val {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (lt : val a < val b) :
    a+b ≠ 0 ∧ val (a+b)=val a := by
  have ne : a+b ≠ 0 := by
    intro he
    have eq := eq_neg_of_add_eq_zero_left he
    have e : val a=val b := eq ▸ padicValRat.neg _
    omega
  exact ⟨ne,padicValRat.add_eq_of_lt ne ha hb lt⟩

private theorem coord_val {k : ℚ} (hk : k ≠ 0) (hv : val k ≠ 0) :
    coordinate k ≠ 0 ∧ val (coordinate k) = min 0 (2*val k) := by
  have v1 : val 1=0 := padicValRat.one
  have v2 : val (-(k^2))=2*val k := by rw [val,padicValRat.neg,padicValRat.pow]; rfl
  have hk2 : -(k^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hk)
  rcases lt_or_gt_of_ne hv with neg|pos
  · obtain ⟨ne,he⟩ := add_val hk2 hk (by omega)
    have hz := add_val ne one_ne_zero (by omega)
    rw [show coordinate k=(-(k^2)+k)+1 by unfold coordinate; ring]
    exact ⟨hz.1,by rw [hz.2,he]; omega⟩
  · obtain ⟨ne,he⟩ := add_val one_ne_zero hk (by omega)
    have hz := add_val ne hk2 (by omega)
    rw [show coordinate k=1+k+ -(k^2) by unfold coordinate; ring]
    exact ⟨hz.1,by rw [hz.2,he]; omega⟩

/-- Every integral specialization of the scaled quadratic coordinate has target divisible by nine. -/
theorem integral_target {n z : ℤ} {r k : ℚ}
    (hn : (n:ℚ)=9*r^3*k) (hz : (z:ℚ)=r*coordinate k) : 9 ∣ n := by
  by_cases hnz : n=0
  · simp [hnz]
  have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hnz
  have hr : r≠0 := by rintro rfl; simp at hn; exact hnz hn
  have hk : k≠0 := by rintro rfl; simp at hn; exact hnz hn
  have v9 : val 9=2 := by
    have v3 : val 3=1 := by simpa [val] using padicValRat.self (p:=3) (by decide : 1<3)
    rw [show (9:ℚ)=(3:ℚ)^2 by norm_num,val,padicValRat.pow]
    change (2:ℤ)*val 3=2
    omega
  have hn' : val (n:ℚ)=2+3*val r+val k := by
    rw [hn,val,padicValRat.mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) hk,
      padicValRat.mul (by norm_num) (pow_ne_zero _ hr),padicValRat.pow]
    change val 9+3*val r+val k=_
    rw [v9]
  have int_nonneg (j : ℤ) : 0≤val (j:ℚ) := by rw [val,padicValRat.of_int]; exact_mod_cast Nat.zero_le _
  have h : 2≤val (n:ℚ) := by
    by_cases h0 : val k=0
    · have := int_nonneg n
      omega
    obtain ⟨hne,hv⟩ := coord_val hk h0
    have hz' : val (z:ℚ)=val r+min 0 (2*val k) := by
      rw [hz,val,padicValRat.mul hr hne]; exact congrArg (val r + ·) hv
    have := int_nonneg z
    omega
  rw [val,padicValRat.of_int] at h
  exact (padicValInt_dvd_iff (p:=3) 2 n).2 (Or.inr (by exact_mod_cast h))

end ThreeCubesResearch.QuadraticMixedCoordinate
