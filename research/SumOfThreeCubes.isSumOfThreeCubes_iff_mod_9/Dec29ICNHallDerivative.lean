import Dec29ICNHallWronskian
import Mathlib.Tactic.NormNum

/-! Three product estimates for the moving-sum chart. -/
namespace ThreeCubesResearch.ICN.Hall.Barrier
open Polynomial

noncomputable def main (a w : P) := a^3*w^6
noncomputable def gap (a w c r f : P) := main a w - c^7*r^3*f
noncomputable def second (a w c r h : P) := 16*main a w - c^7*r^3*h^2
noncomputable def shift (l w c v : P) := l*w^6 - 16*c^7*v^6

theorem main_estimate {a w c r : P} (f : P) (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : c ≠ 0) (hr : r ≠ 0) (hz : gap a w c r f ≠ 0)
    (lt : (gap a w c r f).natDegree < (main a w).natDegree) :
    2*a.natDegree+5*w.natDegree+6*c.natDegree+2*r.natDegree+1 ≤
       (main a w).natDegree + (gap a w c r f).natDegree := by
  have h : main a w ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hw)
  have u := product_bound _ _ (a^2*w^5*c^6*r^2) h hz lt (by
    refine ⟨a*w*((7*derivative c*r+3*c*derivative r)*f+c*r*derivative f) -
      (3*derivative a*w+6*a*derivative w)*c*r*f,?_⟩
    unfold gap main
    simp only [map_sub,derivative_mul,derivative_pow]
    norm_num
    simp only [map_ofNat]
    ring)
  simp (disch := simp [*]) only [natDegree_mul, natDegree_pow] at u
  exact u

theorem second_estimate {a w c r h : P} (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : c ≠ 0) (hr : r ≠ 0) (hh : h ≠ 0) (hz : second a w c r h ≠ 0)
    (lt : (second a w c r h).natDegree < (main a w).natDegree) :
    2*a.natDegree+5*w.natDegree+6*c.natDegree+2*r.natDegree+h.natDegree+1 ≤
       (main a w).natDegree + (second a w c r h).natDegree := by
  have h0 : main a w ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hw)
  have h1 : (16:P)*main a w ≠ 0 := mul_ne_zero (by norm_num) h0
  have deg : ((16:P)*main a w).natDegree = (main a w).natDegree := by
    rw [natDegree_mul (by norm_num) h0,natDegree_ofNat,zero_add]
  have u := product_bound _ _ (a^2*w^5*c^6*r^2*h) h1 hz (by rw [deg]; exact lt) (by
    refine ⟨16*(a*w*((7*derivative c*r+3*c*derivative r)*h+2*c*r*derivative h) -
      (3*derivative a*w+6*a*derivative w)*c*r*h),?_⟩
    unfold second main
    simp only [map_sub,derivative_mul,derivative_pow]
    norm_num
    simp only [map_ofNat]
    ring)
  rw [deg] at u
  simp (disch := simp [*]) only [natDegree_mul, natDegree_pow] at u
  exact u

theorem shift_estimate {l w c v : P} (hl : l ≠ 0) (hw : w ≠ 0)
    (hc : c ≠ 0) (hv : v ≠ 0) (hz : shift l w c v ≠ 0)
    (lt : (shift l w c v).natDegree < (l*w^6).natDegree) :
    5*w.natDegree+6*c.natDegree+5*v.natDegree+1 ≤
       l.natDegree + 6*w.natDegree + (shift l w c v).natDegree := by
  have h0 := mul_ne_zero hl (pow_ne_zero 6 hw)
  have u := product_bound _ _ (w^5*c^6*v^5) h0 hz lt (by
    refine ⟨16*(l*w*(7*derivative c*v+6*c*derivative v) -
      (derivative l*w+6*l*derivative w)*c*v),?_⟩
    unfold shift
    simp only [map_sub,derivative_mul,derivative_pow]
    norm_num
    simp only [map_ofNat]
    ring)
  simp (disch := simp [*]) only [natDegree_mul, natDegree_pow] at u
  exact u

#print axioms main_estimate
#print axioms second_estimate
#print axioms shift_estimate
end ThreeCubesResearch.ICN.Hall.Barrier
