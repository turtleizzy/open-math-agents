import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The reduction at three and arithmetic consequences for regular maps.
The geometric no-loss assertion is proved on paper in Dec29AGITransfer.md. -/
namespace ThreeCubesResearch.AGI

def model {K : Type*} [CommRing K] (c s u v t : K) : K :=
  4*t^3 + 4*c^2*u^2*t - 4*c*s^2*u*t^2 + u*v^2

theorem model_identity {K : Type*} [CommRing K]
    {c s : K} (hc : 4*c^3=1) (hs : s^4=3) (x y z : K) :
    model c s (s^2*(x+y)) (s*(x-y)) (z+c*(x+y)) =
      4*(x^3+y^3+z^3) := by
  unfold model
  linear_combination (x+y)^3 * hc +
    (4*c^2*(x+y)^2*(z+c*(x+y))-4*c*(x+y)*(z+c*(x+y))^2+
      (x+y)*(x-y)^2)*hs

theorem radical_equation {K : Type*} [CommRing K]
    {c : K} (hc : 4*c^3 = 1) :
    4*(c-1)^3 + 12*(c-1)^2 + 12*(c-1) + 3 = 0 := by
  linear_combination hc

/-- The reduction at three in the chart where u equals one. -/
theorem reduced_chart {K : Type*} [CommRing K]
    (h3 : (3:K)=0) (c t v w : K) :
    t^3+c^2*t+v^2=w^3 ↔ c^2*t=(w-t)^3-v^2 := by
  have he : (w-t)^3=w^3-t^3 := by
    linear_combination (w*t^2-w^2*t) * h3
  rw [he]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- The t and u partials suffice on the special boundary. -/
theorem boundary_smooth {K : Type*} [Field K] {u v t c : K}
    (hc : c ≠ 0) (on : t^3 + c^2*u^2*t+u*v^2=0)
    (dt : c^2*u^2 = 0) (du : 2*c^2*u*t + v^2=0) :
    u=0 ∧ v=0 ∧ t=0 := by
  have hu : u=0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hn) dt
  rw [hu] at du on
  simp at du on
  exact ⟨hu,du,on⟩

/-- Intersection of a plane curve with the plane cubic.
One torsion endpoint forces the other endpoint to be torsion. -/
theorem endpoint_torsion {G : Type*} [AddCommGroup G]
    {P Q : G} {i j r : ℕ} (hi : 0 < i) (hr : 0 < r)
    (hq : r • Q = 0) (h : i • P + j • Q = 0) :
    ∃ m : ℕ, 0 < m ∧ m • P = 0 := by
  refine ⟨r*i, Nat.mul_pos hr hi, ?_⟩
  have he := congrArg (fun x : G => r • x) h
  rw [smul_add, smul_zero, ← mul_smul, ← mul_smul, Nat.mul_comm r j, mul_smul j r,
    hq, smul_zero, add_zero] at he
  exact he

/-- Multiply the three model inequalities by 12 and use the distinct
valuation classes of T and (c-1)A. Zeros can be assigned any sufficiently
large integer in this test for 0 ≤ e ≤ 2. -/
def IntegralTest (e A B T : ℤ) : Prop :=
   4*e ≤ 6+12*A ∧ 4*e ≤ 3+12*B ∧ 4*e ≤ 12*T ∧ 4*e ≤ 4+12*A

theorem split_orders (A T : ℤ) : 12*T ≠ 4+12*A := by omega

theorem integral_test_zero (A B T : ℤ) :
    IntegralTest 0 A B T ↔ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ T := by
  unfold IntegralTest
  omega

theorem integral_test_one (A B T : ℤ) :
    IntegralTest 1 A B T ↔ 0 ≤ A ∧ 1 ≤ B ∧ 1 ≤ T := by
  unfold IntegralTest
  omega

theorem integral_test_two (A B T : ℤ) :
    IntegralTest 2 A B T ↔ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ T := by
  unfold IntegralTest
  omega

private theorem cube_residue (x : ℤ) :
    (3 ∣ x ∧ 9 ∣ x^3) ∨
      (3 ∣ x-1 ∧ 9 ∣ x^3-1) ∨ (3 ∣ x+1 ∧ 9 ∣ x^3+1) := by
  rcases (show 3 ∣ x ∨ 3 ∣ x-1 ∨ 3 ∣ x+1 by omega) with h | h | h
  · left
    obtain ⟨u, rfl⟩ := h
    exact ⟨dvd_mul_right _ _, 3*u^3, by ring⟩
  · right; left
    refine ⟨h, ?_⟩
    obtain ⟨u, hu⟩ := h
    rw [show x = 3*u+1 by omega]
    exact ⟨3*u^3+3*u^2+u, by ring⟩
  · right; right
    refine ⟨h, ?_⟩
    obtain ⟨u, hu⟩ := h
    rw [show x = 3*u-1 by omega]
    exact ⟨3*u^3-3*u^2+u, by ring⟩

theorem ordinary_one {x y z : ℤ}
    (h : 3 ∣ x^3+y^3+z^3) (hn : ¬ 9 ∣ x^3+y^3+z^3) :
    3 ∣ x-y ∧ 3 ∣ x+y+z := by
  have a := cube_residue x
  have b := cube_residue y
  have c := cube_residue z
  omega

theorem ordinary_two {x y z : ℤ}
    (ha : 3 ∣ x+y) (hb : 3 ∣ x-y) (ht : 3 ∣ x+y+z) :
    27 ∣ x^3+y^3+z^3 := by
  obtain ⟨i, rfl⟩ : 3 ∣ x := by omega
  obtain ⟨j, rfl⟩ : 3 ∣ y := by omega
  obtain ⟨k, rfl⟩ : 3 ∣ z := by omega
  exact ⟨i^3+j^3+k^3, by ring⟩

section Coefficients
variable {p : ℕ} [Fact p.Prime] {a b A : ℚ} {d : ℕ}

/-- Cube of a normalized coefficient. -/
theorem scaled_valuation (ha : a ≠ 0) (hb : b ≠ 0) (hA : A ≠ 0) :
    padicValRat p (A^3*a^d/b) =
      3 * padicValRat p A + (d:ℤ) * padicValRat p a - padicValRat p b := by
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero d ha)) hb,
      padicValRat.mul (pow_ne_zero 3 hA) (pow_ne_zero d ha),
      padicValRat.pow, padicValRat.pow]
  norm_num

theorem leading_unit (ha : a ≠ 0) (hb : b ≠ 0) (hA : A ≠ 0)
    (h : padicValRat p (A^3*a^d/b) = 0) :
    3 ∣ padicValRat p (b/a^d) := by
  rw [scaled_valuation ha hb hA] at h
  rw [padicValRat.div hb (pow_ne_zero d ha), padicValRat.pow]
  exact ⟨padicValRat p A,by omega⟩

theorem degree_congruence (ha : a ≠ 0) (hA : A ≠ 0)
    (h : padicValRat p (A^3*a^d/a) = 0)
    (ram : ¬ 3 ∣ padicValRat p a) :
    d % 3 = 1 := by
  rw [scaled_valuation ha ha hA] at h
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hz : (3:ℤ) ∣ ((d:ℤ)-1) * padicValRat p a := by
    refine ⟨-padicValRat p A, ?_⟩
    linear_combination h
  have hd := (hp.dvd_or_dvd hz).resolve_right ram
  omega

end Coefficients

#print axioms model_identity
#print axioms radical_equation
#print axioms reduced_chart
#print axioms boundary_smooth
#print axioms endpoint_torsion
#print axioms split_orders
#print axioms integral_test_zero
#print axioms integral_test_one
#print axioms integral_test_two
#print axioms ordinary_one
#print axioms ordinary_two
#print axioms scaled_valuation
#print axioms leading_unit
#print axioms degree_congruence

end ThreeCubesResearch.AGI
