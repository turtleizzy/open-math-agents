import Dec29FXFixedCoefficient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Arithmetic core of Dec29FXFixedGap. -/
namespace ThreeCubesResearch.FX.FixedOne

theorem gap_curve {x y z n P : ℚ} (hn : 4*n = 1-P^2)
    (hh : x+y=1) (hf : n = z^3+x^3+y^3) :
    -4*z^3=P^2+3*(x-y)^2 := by
  have he : x^3+y^3 = q x y := by
    rw [← pair x y,hh,one_mul]
  unfold q at he
  linear_combination -hn+4*hf+4*he+(x+y+1)*hh

theorem gap_cubes {t z P : ℚ} (hp : 0 < P)
    (h : -4*z^3=P^2+3*t^2) :
    ((P+t)/(-2*z))^3+((P-t)/(-2*z))^3=P := by
  have hz : z ≠ 0 := by
    intro he
    rw [he] at h
    nlinarith [sq_pos_of_pos hp,sq_nonneg t]
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 3 (mul_ne_zero (by norm_num) hz))]
  linear_combination -2*P*h

theorem gap_no_pair {P n : ℚ} (hn : 4*n = 1-P^2)
    (hp : 0 < P) (hpv : ∀ a b : ℚ, a^3+b^3 ≠ P) :
    ¬∃ x y z : ℚ, n = z^3+x^3+y^3 ∧ x+y=1 := by
  rintro ⟨x,y,z,hf,hh⟩
  exact hpv _ _ (gap_cubes hp (gap_curve hn hh hf))

theorem gap_class {P n c p j : ℤ} (hn : 4*n = 1-P^2)
    (hp : P=1-2*p^2*c+p^3*j) :
    p^3 ∣ 4*(n-p^2*c) := by
  refine ⟨-2*j-p*(p*j-2*c)^2,?_⟩
  linear_combination hn-(P+(1-2*p^2*c+p^3*j))*hp

theorem gap_mod_three (x y z : ZMod 9)
    (h : x^3+y^3+z^3=6) : 3*(x+y)=3 := by
  have b : ∀ p q r : ZMod 9,
      (p=0 ∨ p=1 ∨ p = -1) → (q=0 ∨ q=1 ∨ q = -1) →
      (r=0 ∨ r=1 ∨ r = -1) → p+q+r=6 → p = -1 ∧ q = -1 := by
    intro p q r hp hq hr
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
      rcases hr with rfl|rfl|rfl <;> decide
  have t : ∀ x : ZMod 9, x^3=0 ∨ x^3=1 ∨ x^3 = -1 := by decide
  have c : ∀ x : ZMod 9, x^3 = -1 → 3*x = -3 := by decide
  obtain ⟨p,q'⟩ := b _ _ _ (t x) (t y) (t z) h
  rw [mul_add,c x p,c y q']
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem gap_mod_two (x y z : ZMod 8)
    (h : x^3+y^3+z^3=2) (he : 4*(x+y)=0) : x+y=2 := by
  have a : ∀ x y z : ZMod 8, x^3+y^3+z^3=2 → 4*(x+y)=0 → x+y=2 := by decide
  exact a x y z h he

theorem gap_q_square {n p r z x y c j : ℤ}
    (hn : n=p^2*c+p^3*j)
    (hz : p ∣ z) (hr : x+y=(p*r)^2)
    (hf : n=z^3+x^3+y^3) (hp : p ≠ 0) :
    p ∣ c-3*(r*x)^2 := by
  obtain ⟨s,hs⟩ := hz
  have hy : y=(p*r)^2-x := by linarith
  rw [hs,hy] at hf
  have h : c-3*(r*x)^2=p*(s^3+p^3*r^6-3*p*r^4*x-j) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination hf-hn
  exact ⟨_,h⟩

/-- A local valuation-two witness forces the same valuation in a
    divisible pair sum. The integer n can itself be a lifted residue. -/
theorem gap_valuation {p n z x y : ℤ} (hp : Prime p) (hp3 : ¬p ∣ 3)
    (hn : p^2 ∣ n) (hn3 : ¬p^3 ∣ n)
    (hh : p ∣ x+y) (hf : n=z^3+x^3+y^3) :
    p ∣ z ∧ p^2 ∣ x+y ∧ ¬p^3 ∣ x+y := by
  have e : n = z^3+(x+y)*q x y := by rw [pair,hf]; ring
  have pn : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hn
  have pz : p ∣ z := by
    apply hp.dvd_of_dvd_pow (n := 3)
    rw [show z^3 = n-(x+y)*q x y by linear_combination -e]
    exact dvd_sub pn (dvd_mul_of_dvd_left hh _)
  have pz3 : p^3 ∣ z^3 := pow_dvd_pow_of_dvd pz _
  have pq : ¬ p ∣ q x y := by
    intro h
    have hs : p ∣ 3*x^2 := by
      rw [show 3*x^2 = q x y-(x+y)*(y-2*x) by unfold q; ring]
      exact dvd_sub h (dvd_mul_of_dvd_left hh _)
    have px := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hs).resolve_left hp3)
    have py : p ∣ y := by simpa using dvd_sub hh px
    apply hn3
    rw [hf]
    exact dvd_add (dvd_add pz3 (pow_dvd_pow_of_dvd px _)) (pow_dvd_pow_of_dvd py _)
  refine ⟨pz,?_,?_⟩
  · have hq : p^2 ∣ (x+y)*q x y := by
      rw [show (x+y)*q x y = n-z^3 by linear_combination -e]
      exact dvd_sub hn (dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) pz3)
    obtain ⟨a,ha⟩ := hh
    obtain ⟨b,hb⟩ := hq
    rw [ha] at hb ⊢
    have hm : p ∣ a*q x y := by
      refine ⟨b,?_⟩
      apply mul_left_cancel₀ hp.ne_zero
      linear_combination hb
    obtain ⟨c,hc⟩ := (hp.dvd_or_dvd hm).resolve_right pq
    exact ⟨c,by rw [hc]; ring⟩
  · intro h
    apply hn3
    rw [e]
    exact dvd_add pz3 (dvd_mul_of_dvd_left h _)

theorem gap_example :
    (-30 : ℤ) = (-2220422932)^3 + 2218888517^3 + 283059965^3 ∧
    4*(-30 : ℤ) = 1-11^2 ∧ (-30 : ℤ)%9=6 := by norm_num

#print axioms gap_valuation
#print axioms gap_example
#print axioms gap_curve
#print axioms gap_cubes
#print axioms gap_no_pair
#print axioms gap_class
#print axioms gap_mod_three
#print axioms gap_mod_two
#print axioms gap_q_square
end ThreeCubesResearch.FX.FixedOne
