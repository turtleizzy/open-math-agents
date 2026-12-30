import Mathlib

/-! An irrational double root of a polynomial of degree at most five over a coefficient field. -/
namespace ThreeCubesResearch.IX.Axis

open Polynomial

section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {x y : E} {P : K[X]}

theorem large_degree (hi : x ∉ (algebraMap K E).range)
    (hp : P ≠ 0) (hx : aeval x P = 0) :
    IsIntegral K x ∧ 2 ≤ (minpoly K x).natDegree := by
  have h : IsAlgebraic K x := ⟨P,hp,hx⟩
  have d := minpoly.natDegree_pos h.isIntegral
  have hn : (minpoly K x).natDegree ≠ 1 := mt minpoly.natDegree_eq_one_iff.mp hi
  exact ⟨h.isIntegral,by omega⟩

variable [CharZero K]

theorem simple_minpoly (hi : IsIntegral K x) :
    aeval x (derivative (minpoly K x)) ≠ 0 := by
  intro hz
  have hp := (minpoly.natDegree_pos hi).ne'
  exact (natDegree_derivative_lt hp).not_ge
    (natDegree_le_of_dvd (minpoly.dvd K x hz) (derivative_ne_zero.mpr hp))

theorem double_root (hi : x ∉ (algebraMap K E).range)
    (hp : P ≠ 0) (hx : aeval x P = 0) (h' : aeval x (derivative P) = 0) :
    minpoly K x ^ 2 ∣ P ∧ 4 ≤ P.natDegree := by
  obtain ⟨hInt,hd⟩ := large_degree hi hp hx
  have h2 : minpoly K x ^ 2 ∣ P := by
    obtain ⟨L,hL⟩ := minpoly.dvd K x hx
    rw [hL,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval K x,zero_mul,add_zero] at h'
    rw [hL,pow_two]
    exact mul_dvd_mul_left _ (minpoly.dvd K x
      ((mul_eq_zero.mp h').resolve_left (simple_minpoly hInt)))
  have hlow := natDegree_le_of_dvd h2 hp
  rw [natDegree_pow] at hlow
  exact ⟨h2,by omega⟩

theorem quintic_shape (hi : x ∉ (algebraMap K E).range)
    (hp : P ≠ 0) (hx : aeval x P = 0) (h' : aeval x (derivative P) = 0)
    (hu : P.natDegree ≤ 5) :
    Prime (minpoly K x) ∧ (minpoly K x).natDegree = 2 ∧
      ∃ L : K[X], L ≠ 0 ∧ L.natDegree ≤ 1 ∧ P = minpoly K x ^ 2 * L := by
  obtain ⟨hInt,hd⟩ := large_degree hi hp hx
  obtain ⟨L,hL⟩ := (double_root hi hp hx h').1
  have hn : L ≠ 0 := fun h => hp (by rw [hL,h,mul_zero])
  rw [hL,natDegree_mul (pow_ne_zero _ (minpoly.ne_zero hInt)) hn,natDegree_pow] at hu
  exact ⟨(minpoly.irreducible hInt).prime,by omega,L,hn,by omega,hL⟩

theorem other_axis (hi : x ∉ (algebraMap K E).range)
    (hp : P ≠ 0) (hx : aeval x P = 0) (h' : aeval x (derivative P) = 0)
    (hu : P.natDegree ≤ 5) (hj : y ∉ (algebraMap K E).range) (hy : aeval y P = 0) :
    aeval y (minpoly K x) = 0 := by
  obtain ⟨-, - ,L,hn,hl,hL⟩ := quintic_shape hi hp hx h' hu
  rw [hL,map_mul,map_pow] at hy
  rcases mul_eq_zero.mp hy with hh|hh
  · exact eq_zero_of_pow_eq_zero hh
  · have h1 := (large_degree hj hn hh).2
    have h2 := natDegree_le_of_dvd (minpoly.dvd K y hh) hn
    omega

end

#print axioms large_degree
#print axioms simple_minpoly
#print axioms double_root
#print axioms quintic_shape
#print axioms other_axis

end ThreeCubesResearch.IX.Axis
