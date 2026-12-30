import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-! Distinct roots of a binomial stay distinct on reduction away from its exponent and constant. -/
namespace ThreeCubesResearch.CubeDetect

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  {x y : R} {d : ℕ}

theorem separate (f : R →+* S) (hd : (d:S)≠0)
    (e : x^d=y^d) (n : f x≠0) (i : f x=f y) : x=y := by
  by_contra t
  have w : (∑ j ∈ range d, x^j*y^(d-1-j))*(x-y)=0 := by rw [geom_sum₂_mul,e,sub_self]
  have u := (mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr t)
  have v := congrArg f u
  rw [map_sum,map_zero] at v
  have z : (∑ j ∈ range d, f (x^j*y^(d-1-j))) = ∑ _j ∈ range d, f x^(d-1) := by
    apply sum_congr rfl
    intro j h
    replace h := mem_range.mp h
    rw [map_mul,map_pow,map_pow,←i,←pow_add,show j+(d-1-j)=d-1 by omega]
  rw [z,sum_const,card_range,nsmul_eq_mul] at v
  exact (mul_ne_zero hd (pow_ne_zero _ n)) v

theorem primitive_image (f : R →+* S) (hd : (d:S)≠0) (v : IsPrimitiveRoot x d) :
    IsPrimitiveRoot (f x) d := by
  refine ⟨by rw [←map_pow,v.pow_eq_one,map_one],?_⟩
  intro k h
  apply v.dvd_of_pow_eq_one
  apply separate f hd
  · rw [←pow_mul,mul_comm,pow_mul,v.pow_eq_one,one_pow,one_pow]
  · rw [map_pow,h]; exact one_ne_zero
  rw [map_pow,h,map_one]

#print axioms separate
#print axioms primitive_image

end ThreeCubesResearch.CubeDetect
