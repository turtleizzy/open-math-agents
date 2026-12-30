import Dec30QCLineLift

/-! Every primitive admissible direction yields a nonempty line of solutions. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {A : Type*} [CommRing A]

def dx (M N R S : A) := N^3-9*M^3*(R-S)
def dy (M N S : A) := -(3*M*N)*(S-3*M^3)
def dz (M N R S : A) := 3*M*N*(R-S-3*M^3)

variable {M N R S x y z : ℤ}

theorem cop_dx (hf : Frame M N R S) : IsCoprime (dx M N R S) (3*M*N) := by
  have hm := hf.cop.of_mul_right_left
  have hs : IsCoprime N (R-S) := by
    have hs₀ : IsCoprime N (S^2) := hf.cop.of_mul_right_right.pow_right
    have hs₁ := hs₀.add_mul_right_right (-N^2)
    rw [show S^2+(-N^2)*N=(-R)*(R-S) by linear_combination hf.size] at hs₁
    exact hs₁.of_mul_right_right
  apply IsCoprime.mul_right
  · have h₁ : IsCoprime (N^3) (3*M) := hm.pow_left
    convert h₁.add_mul_right_left (-3*M^2*(R-S)) using 1 <;> try rfl
    unfold dx
    ring
  · have h₉ : IsCoprime N (9*M^3) :=
      (show IsCoprime N ((3*M)^3) from hm.pow_right).of_isCoprime_of_dvd_right ⟨3,by ring⟩
    convert (h₉.mul_right hs).neg_right.symm.add_mul_right_left (N^2) using 1 <;> try rfl
    unfold dx
    ring

theorem det (hf : Frame M N R S) :
    dx M N R S=(R-S-3*M^3)^2+(R+3*M^3)*(S-3*M^3) := by
  unfold dx
  linear_combination -hf.size

theorem row_iff :
    Row M N R S x y z ↔ (R-S-3*M^3)*y+(S-3*M^3)*z=1 ∧
                       -(R+3*M^3)*y+(R-S-3*M^3)*z=3*M*N*x := by
  constructor
  · intro h
    constructor
    · linear_combination h.fst
    · linear_combination h.snd - h.fst
  · rintro ⟨h,k⟩
    constructor
    · linear_combination h
    · linear_combination h+k

theorem row_exists (hf : Frame M N R S) (hc : IsCoprime (R-S-3*M^3) (S-3*M^3)) :
    ∃ x y z, Row M N R S x y z := by
  obtain ⟨y,z,e⟩ := hc
  obtain ⟨u,v,f⟩ := cop_dx hf
  let w := -(R+3*M^3)*y+(R-S-3*M^3)*z
  refine ⟨w*v,y+(S-3*M^3)*u*w,z-(R-S-3*M^3)*u*w,row_iff.mpr ⟨?_,?_⟩⟩
  · linear_combination e
  · have ew : w= -(R+3*M^3)*y+(R-S-3*M^3)*z := rfl
    linear_combination u*w*det hf - w*f - ew

theorem row_cop (h : Row M N R S x y z) : IsCoprime y z := ⟨_,_,(row_iff.mp h).1⟩

theorem along (hf : Frame M N R S) (hr : Row M N R S x y z) (j : ℤ) :
    Row M N R S (x+j*dx M N R S) (y+j*dy M N S) (z+j*dz M N R S) := by
  obtain ⟨e,f⟩ := row_iff.mp hr
  apply row_iff.mpr
  unfold dy dz
  constructor
  · linear_combination e
  · linear_combination f - j*(3*M*N)*det hf

#print axioms cop_dx
#print axioms row_exists
#print axioms row_cop
#print axioms along

end Line

end ThreeCubesResearch.QC
