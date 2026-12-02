import PairwisePrimeDirectionCharts
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The midpoint quadric for equal cubic levels, with a smooth residue point
at every good prime for directions whose coordinates are pairwise coprime. -/
namespace ThreeCubesResearch.MidpointPrimeDirections
open PairwisePrimeDirectionCharts

def cubes {K : Type*} [CommRing K] (a b c : K) := a^3+b^3+c^3

theorem midpoint {K : Type*} [CommRing K] (d h a b c u v w : K) :
    4*(cubes (d*u+h*a) (d*v+h*b) (d*w+h*c)-d^3*cubes u v w)=
      h*(3*(a*(2*d*u+h*a)^2+b*(2*d*v+h*b)^2+c*(2*d*w+h*c)^2)+h^2*cubes a b c) := by
  unfold cubes
  ring

theorem equal_levels {d h a b c u v w : ℤ} (hn : h≠0) :
    cubes (d*u+h*a) (d*v+h*b) (d*w+h*c)=d^3*cubes u v w ↔
      3*(a*(2*d*u+h*a)^2+b*(2*d*v+h*b)^2+c*(2*d*w+h*c)^2)+h^2*cubes a b c=0 := by
  have id := midpoint d h a b c u v w
  constructor
  · intro eq
    exact (mul_eq_zero.mp (by rw [←id,eq];ring)).resolve_left hn
  · intro eq
    rw [eq,mul_zero] at id
    linarith only [id]

open Polynomial in
theorem binary {K : Type*} [Field K] [Fintype K] (odd : Fintype.card K % 2=1)
    {a b : K} (ha : a≠0) (hb : b≠0) (t : K) :
    ∃ x y : K, a*x^2+b*y^2=t := by
  have hb' := degree_quadratic (b:=(0:K)) (c:= -t) hb
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic (degree_C_mul_X_pow 2 ha) hb' odd
  simp at h
  exact ⟨x,y,by linear_combination h⟩

private theorem two_units {K : Type*} [Field K] [Fintype K] (odd : Fintype.card K%2=1)
    (three : (3:K)≠0) {a b : K} (ha : a≠0) (hb : b≠0) (c : K) :
    ∃ x y z : K, 3*(a*x^2+b*y^2+c*z^2)+cubes a b c=0 ∧
      (a*x≠0 ∨ b*y≠0 ∨ c*z≠0) := by
  by_cases hc : c=0
  · subst c
    by_cases van : cubes a b 0=0
    · have sum : a^3+b^3=0 := by simpa [cubes] using van
      let r := -b/a
      have unit : r^3=1 := by
        dsimp [r]
        field_simp [ha]
        linear_combination -sum
      have fourth : r^4=r := by rw [show 4=3+1 by decide,pow_succ,unit,one_mul]
      have rel : a*r+b=0 := by dsimp [r];field_simp;ring
      refine ⟨r^2,1,0,?_,Or.inr (Or.inl (by simpa using hb))⟩
      rw [van]
      simp only [zero_mul,add_zero,one_pow,mul_one,←pow_mul,show 2*2=4 by decide,fourth,rel,mul_zero]
    · obtain ⟨x,y,eq⟩ := binary odd ha hb (-cubes a b 0/3)
      have sol : 3*(a*x^2+b*y^2+(0:K)*0^2)+cubes a b 0=0 := by
        rw [zero_mul,add_zero,eq];field_simp;ring
      refine ⟨x,y,0,sol,?_⟩
      by_contra! allzero
      have xz := (mul_eq_zero.mp allzero.1).resolve_left ha
      have yz := (mul_eq_zero.mp allzero.2.1).resolve_left hb
      exact van (by simpa [xz,yz] using sol)
  · obtain ⟨x,y,eq⟩ := binary odd ha hb (-cubes a b c/3-c)
    refine ⟨x,y,1,?_,Or.inr (Or.inr (by simpa using hc))⟩
    rw [eq];field_simp;ring

theorem smooth_residue {K : Type*} [Field K] [Fintype K] (odd : Fintype.card K%2=1)
    (three : (3:K)≠0) (a b c : K) (pairwise : avoids_axes a b c) :
    ∃ x y z : K, 3*(a*x^2+b*y^2+c*z^2)+cubes a b c=0 ∧
      (a*x≠0 ∨ b*y≠0 ∨ c*z≠0) := by
  by_cases ha : a=0
  · subst a
    have hb : b≠0 := pairwise.1.resolve_left (not_not.mpr rfl)
    have hc : c≠0 := pairwise.2.1.resolve_left (not_not.mpr rfl)
    obtain ⟨y,z,x,eq,s⟩ := two_units odd three hb hc 0
    exact ⟨x,y,z,by simpa [cubes] using eq,by simpa [or_comm,or_left_comm,or_assoc] using s⟩
  by_cases hb : b=0
  · subst b
    have hc : c≠0 := pairwise.2.2.resolve_left (not_not.mpr rfl)
    obtain ⟨x,z,y,eq,s⟩ := two_units odd three ha hc 0
    exact ⟨x,y,z,by simpa [cubes] using eq,by simpa [or_comm,or_left_comm,or_assoc] using s⟩
  exact two_units odd three ha hb c

#print axioms midpoint
#print axioms equal_levels
#print axioms smooth_residue
end ThreeCubesResearch.MidpointPrimeDirections
