import Dec30NXDGapGap
import Dec27QuadCubic
import Dec26NormAtTwo

/-! Distinguishing two translated cubics using consecutive moments over prime fields. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

open Finset

variable {p k h : ℕ} [hp : Fact p.Prime]

theorem choose_unit (l : k≤h) (b : h<p) : (h.choose k : ZMod p)≠0 := by
  intro e
  have g := (ZMod.natCast_eq_zero_iff _ _).mp e
  have v : p∣h.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial l]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left g _) _
  exact b.not_ge (hp.out.dvd_factorial.mp v)

omit hp in
theorem single_term {i : ℕ} (small : 3*i < 3*k+(p-1)) (large : 3*k<p-1) :
    p-1∣3*i+(p-1-3*k) ↔ i=k := by
  constructor
  · rintro ⟨j,e⟩
    have f : (p-1)*j<(p-1)*2 := by omega
    have g := Nat.lt_of_mul_lt_mul_left f
    interval_cases j <;> simp at e <;> omega
  rintro rfl
  exact ⟨1,by omega⟩

theorem moment (b : 3*h < 3*k+(p-1)) (d : 3*k<p-1) (e : k≤h) (a : ZMod p) :
    (∑ x : (ZMod p)ˣ, (-2*(x:ZMod p)^3+a)^h*(x:ZMod p)^(p-1-3*k)) =
      (-2)^k * a^(h-k) * (h.choose k : ZMod p) * (-1) := by
  simp_rw [add_pow,sum_mul]
  rw [sum_comm]
  have term (i : ℕ) :
      (∑ x : (ZMod p)ˣ, (-2*(x:ZMod p)^3)^i*a^(h-i)*(h.choose i:ZMod p)*
        (x:ZMod p)^(p-1-3*k)) =
      (-2)^i*a^(h-i)*(h.choose i:ZMod p)*(if p-1∣3*i+(p-1-3*k) then -1 else 0) := by
    have u := FiniteField.sum_pow_units (ZMod p) (3*i+(p-1-3*k))
    rw [ZMod.card] at u
    rw [←u,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [pow_add,pow_mul]
    ring
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [term,if_pos ((single_term (i:=k) (by omega) d).mpr rfl)]
  intro i j u
  have l := mem_range.mp j
  rw [term,if_neg (mt (single_term (i:=i) (by omega) d).mp u),mul_zero]

#print axioms moment

end AGap

end ThreeCubesResearch.NX
