import RamifiedSinglePrimeDirection
import CubeDescentFamily
import Mathlib

/-! Primitive leading prime after dividing the residual quadratic by its
content. The extra permissible factor two repairs the all-odd input. -/
namespace ThreeCubesResearch.RamifiedParityContent
open RamifiedPrimeDirectionSquare CubeDescentFamily SumOfThreeCubes

theorem content_prime (n a b c u l h g q S : ℤ)
    (source : a^3+(-a+9*b)^3+(3*c)^3=27*n) (unit : ¬(3:ℤ)∣l)
    (gn : g≠0) (qp : Prime q) (level : leading u l h=g*q)
    (gm : g∣middle a b c u l h) (gc : g∣constant a b c u l h)
    (square : S^2=(middle a b c u l h)^2-4*leading u l h*constant a b c u l h) :
    IsSumOfThreeCubes n := by
  obtain ⟨m,em⟩ := gm
  obtain ⟨c₁,ec⟩ := gc
  rw [em,ec,level] at square
  have factor : S^2=g^2*(m^2-4*q*c₁) := by linear_combination square
  obtain ⟨s,eq⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp (show g^2∣S^2 from ⟨_,factor⟩)
  have norm : s^2=m^2-4*q*c₁ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 gn)
    rw [eq] at factor
    linear_combination factor
  obtain ⟨t,root⟩ := RamifiedSinglePrimeDirection.integer_root q c₁ m s qp norm
  apply RamifiedPrimeDirectionSquare.represents n a b c u l h t source unit
  rw [level,em,ec]
  linear_combination g*root

theorem even_coefficients (a b c u l h : ℤ)
    (one : (a:ZMod 2)=(-a+9*b:ℤ)) (two : (a:ZMod 2)=(3*c:ℤ))
    (even : (2:ℤ)∣leading u l h) : (2:ℤ)∣middle a b c u l h ∧ (2:ℤ)∣constant a b c u l h := by
  have finite : ∀ a b c u l h : ZMod 2, a= -a+9*b → a=3*c → leading u l h=0 →
      middle a b c u l h=0 ∧ constant a b c u l h=0 := by decide +kernel
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (leading u l h) 2).mpr even
  unfold leading at z finite
  push_cast at z one two
  obtain ⟨m,k⟩ := finite a b c u l h one two z
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    unfold middle at *
    push_cast
    exact m
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    unfold constant at *
    push_cast
    exact k

theorem twice_prime (n a b c u l h q S : ℤ)
    (source : a^3+(-a+9*b)^3+(3*c)^3=27*n) (unit : ¬(3:ℤ)∣l)
    (one : (a:ZMod 2)=(-a+9*b:ℤ)) (two : (a:ZMod 2)=(3*c:ℤ))
    (qp : Prime q) (level : leading u l h=2*q)
    (square : S^2=(middle a b c u l h)^2-4*leading u l h*constant a b c u l h) :
    IsSumOfThreeCubes n := by
  obtain ⟨m,k⟩ := even_coefficients a b c u l h one two ⟨q,level⟩
  exact content_prime n a b c u l h 2 q S source unit (by decide) qp level m k square

def vector (a b c t : ℤ) : Vector := ![b^2,-(a^2+t*c^2),t*b^2]

theorem tangent (a b c t : ℤ) : polar ![a,b,c] (vector a b c t)=0 := by
  change a^2*b^2+b^2*(-(a^2+t*c^2))+c^2*(t*b^2)=0
  ring

theorem congruence (a b c t : ℤ) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (rt : (t:ZMod 4)=2) : (total (vector a b c t):ZMod 4)=2 := by
  have odd_square (x : ℤ) (ox : Odd x) : (x:ZMod 4)^2=1 := by
    obtain ⟨y,hy⟩ := ox
    rw [hy];push_cast
    exact (show ∀z:ZMod 4,(2*z+1)^2=1 by decide) _
  change (((b^2)^3+(-(a^2+t*c^2))^3+(t*b^2)^3:ℤ):ZMod 4)=2
  push_cast
  rw [odd_square _ oa,odd_square _ ob,odd_square _ oc,rt]
  decide

theorem nondegenerate (a b c : ℤ) (oa : Odd a) (ob : Odd b) (oc : Odd c) :
    ∃ V : Vector, polar ![a,b,c] V=0 ∧ polar V ![a,b,c]≠0 ∧ (total V:ZMod 4)=2 := by
  let B (t : ℤ) := polar (vector a b c t) ![a,b,c]
  have form (t : ℤ) : B t=(b^2)^2*a+(-(a^2+t*c^2))^2*b+(t*b^2)^2*c := rfl
  have relation : 3*B 6-2*B 2-B 10=8*b*a^2*c^2 := by
    rw [form,form,form]
    ring
  have odd_nz {x : ℤ} (ox : Odd x) : x≠0 := by obtain ⟨y,hy⟩ := ox;omega
  have nz : 8*b*a^2*c^2≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (odd_nz ob))
    (pow_ne_zero _ (odd_nz oa))) (pow_ne_zero _ (odd_nz oc))
  have hit : B 2≠0 ∨ B 6≠0 ∨ B 10≠0 := by
    by_contra! bad
    rw [bad.1,bad.2.1,bad.2.2] at relation
    apply nz
    linarith
  have take (t : ℤ) (ht : (t:ZMod 4)=2) (hn : B t≠0) :
      ∃ V : Vector, polar ![a,b,c] V=0 ∧ polar V ![a,b,c]≠0 ∧ (total V:ZMod 4)=2 :=
    ⟨vector a b c t,tangent ..,hn,congruence a b c t oa ob oc ht⟩
  rcases hit with h | h | h
  · exact take 2 (by decide) h
  · exact take 6 (by decide) h
  · exact take 10 (by decide) h

#print axioms content_prime
#print axioms even_coefficients
#print axioms twice_prime
#print axioms nondegenerate
end ThreeCubesResearch.RamifiedParityContent
