import Dec29ICNLine
import Mathlib.FieldTheory.Finite.Basic

/-! Prime divisors of the auxiliary coefficient of the normalized plane. -/

namespace ThreeCubesResearch.ICN.Line.RankThree

theorem cube_injective {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    {u v : ZMod p} (e : u^3 = v^3) : u = v := by
  have h (w : ZMod p) : w^p = w := ZMod.pow_card w
  have he : p = 3*(p/3)+2 := by omega
  have h₁ : u^2 = v^2 := by
    have e₀ : u^(p+1) = v^(p+1) := by
      rw [show p+1 = 3*(p/3+1) by omega,pow_mul,pow_mul,e]
    simpa [pow_succ,h] using e₀
  calc
    u = u^p := (h u).symm
    _ = u^(3*(p/3)+2) := congrArg (fun k => u^k) he
    _ = v^(3*(p/3)+2) := by rw [pow_add,pow_add,pow_mul,pow_mul,e,h₁]
    _ = v := (congrArg (fun k => v^k) he.symm).trans (h v)

theorem inert_unit {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (h2 : (2:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0)
    {d w Y : ZMod p} (hw : w ≠ 0) (e : d^2 + 27*w^2 = 4*Y) :
    Y ≠ 0 := by
  intro h
  rw [h, mul_zero] at e
  have he : (d-3*w)^3 = (6*w)^3 := by linear_combination (d-9*w)*e
  have ee := cube_injective hp he
  apply mul_ne_zero (pow_ne_zero 2 h2) (mul_ne_zero (pow_ne_zero 3 h3) (pow_ne_zero 2 hw))
  linear_combination e - (d+9*w)*ee

theorem root_at_cut {K : Type*} [Field K] {q c n : K}
    (h3 : (3:K) ≠ 0) (hc : c ≠ 0) (he : cut q n c = 0) :
    (q/(3*c))^3 = n := by
  rw [div_pow,div_eq_iff (pow_ne_zero 3 (mul_ne_zero h3 hc))]
  unfold cut at he
  linear_combination he

theorem local_point {K : Type*} [Field K] {m n c r : K} (hr : r ≠ 0)
    (h : m = (n-c^3)*r^3) :
    c^3 + m*(1/r)^3 = n := by
  rw [div_pow,one_pow,h,mul_assoc,mul_one_div,div_self (pow_ne_zero 3 hr)]
  ring

#print axioms cube_injective
#print axioms inert_unit
#print axioms root_at_cut
#print axioms local_point

end ThreeCubesResearch.ICN.Line.RankThree
