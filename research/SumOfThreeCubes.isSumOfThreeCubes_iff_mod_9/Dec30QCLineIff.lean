import Dec30QCLineX
import Dec30QCLineY
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! An exact test for a family of lines. No divisibility on the output coordinates remains. -/
namespace ThreeCubesResearch.QC

namespace Line

open SumOfThreeCubes

variable {M N R S x y z n L e : ℤ}

theorem recover (hf : Frame M N R S) (h : Test M N R S n L e) :
    ∃ x y z : ℤ, Row M N R S x y z ∧ x^3+y^3+z^3=n ∧
      L=N*x+3*M^2*e ∧ e=y+z := by
  obtain ⟨x,hx⟩ := first_int hf h
  obtain ⟨y,hy⟩ := second_int hf h
  have hL : L=N*x+3*M^2*e := by linear_combination hx
  let z := e-y
  have he : e=y+z := by unfold z; ring
  have hr : Row M N R S x y z := by
    have a : (R-S)*y+S*z=1+3*M^3*(y+z) := by
      unfold z
      linear_combination -hy
    refine ⟨a,mul_left_cancel₀ (tilt_ne hf) ?_⟩
    have hm := h.mark
    rw [hL,he] at hm
    unfold P at hm
    rw [←hf.size] at hm
    linear_combination hm - (R+S)*a
  refine ⟨x,y,z,hr,mul_left_cancel₀ (pow_ne_zero 3 hf.nz) ?_,hL,he⟩
  rw [(lift hf hr).level,h.level,hL,he]

theorem represents (hf : Frame M N R S) (h : Test M N R S n L e) :
    IsSumOfThreeCubes n := by
  obtain ⟨x,y,z,_,he,_⟩ := recover hf h
  exact ⟨x,y,z,he.symm⟩

theorem iff_row (hf : Frame M N R S) :
    (∃ L e : ℤ, Test M N R S n L e) ↔
      ∃ x y z : ℤ, Row M N R S x y z ∧ x^3+y^3+z^3=n := by
  constructor
  · rintro ⟨L,e,h⟩
    obtain ⟨x,y,z,hr,he,_⟩ := recover hf h
    exact ⟨x,y,z,hr,he⟩
  · rintro ⟨x,y,z,hr,rfl⟩
    exact ⟨_,_,lift hf hr⟩

#print axioms recover
#print axioms represents
#print axioms iff_row

end Line

end ThreeCubesResearch.QC
