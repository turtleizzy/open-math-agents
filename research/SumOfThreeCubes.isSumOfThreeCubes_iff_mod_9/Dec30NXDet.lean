import Dec30NXPlane

/-! The two coefficient rows and the plane row make a square matrix of determinant minus the flag denominator. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def coeffs (v l : Vec Eis) : Vec Eis :=
  ⟨coeff v l ⟨1,0,0⟩,coeff v l ⟨0,1,0⟩,coeff v l ⟨0,0,1⟩⟩

def reRow (v l : Vec Eis) : Vec ℤ :=
  ⟨(coeffs v l).r.re,(coeffs v l).s.re,(coeffs v l).t.re⟩

def imRow (v l : Vec Eis) : Vec ℤ :=
  ⟨(coeffs v l).r.im,(coeffs v l).s.im,(coeffs v l).t.im⟩

theorem linear_coeff (v l : Vec Eis) (x : Vec ℤ) :
    coeff v l x=dot (coeffs v l) (liftInts x) := by
  simp only [coeffs,coeff,dot,cross,move,liftInts,Int.cast_one,Int.cast_zero]
  ring

theorem re_coeff (v l : Vec Eis) (x : Vec ℤ) :
    (coeff v l x).re=dot (reRow v l) x := by
  rw [linear_coeff]
  simp [dot,liftInts,reRow,re_mul]

theorem im_coeff (v l : Vec Eis) (x : Vec ℤ) :
    (coeff v l x).im=dot (imRow v l) x := by
  rw [linear_coeff]
  simp [dot,liftInts,imRow,im_mul]

theorem coeff_chart {v l : Vec Eis} (u : zeroLine v) (hl : dot l (dual v)=1)
    (p : Eis) :
    coeff v l (triples v p) = denominator v*p := by
  have e : (denominator v:Eis) = modulus v := (modulus_formula v).symm
  have t := edge_iff.mp (chart p u)
  change cross v (move W (star W) v (liftInts (triples v p))) =
    sc (modulus v*p) (dual v) at t
  rw [coeff,t,e]
  simp only [dot,sc] at hl ⊢
  linear_combination (modulus v*p)*hl

theorem re_chart {v l : Vec Eis} (u : zeroLine v) (hl : dot l (dual v)=1)
    (p : Eis) : dot (reRow v l) (triples v p) = denominator v*p.re := by
  rw [←re_coeff,coeff_chart u hl]
  simp [re_mul]

theorem im_chart {v l : Vec Eis} (u : zeroLine v) (hl : dot l (dual v)=1)
    (p : Eis) : dot (imRow v l) (triples v p) = denominator v*p.im := by
  rw [←im_coeff,coeff_chart u hl]
  simp [im_mul]

theorem cross_pair {R : Type*} [CommRing R] (r s x y : Vec R) :
    dot (cross x y) (cross r s) =
      dot r x*dot s y-dot r y*dot s x := by
  simp only [dot,cross]
  ring

theorem determinant {v l : Vec Eis} (u : zeroLine v) (hl : dot l (dual v)=1)
    (hd : denominator v≠0) :
    dot (normal v) (cross (reRow v l) (imRow v l)) = -denominator v := by
  have h := cross_pair (reRow v l) (imRow v l) (triples v 1) (triples v W)
  rw [area_int u,re_chart u hl,re_chart u hl,im_chart u hl,im_chart u hl] at h
  simp only [W,re_one,im_one,dot,sc] at h
  apply mul_left_cancel₀ hd
  simp only [dot]
  linear_combination -h

#print axioms linear_coeff
#print axioms coeff_chart
#print axioms determinant

end ThreeCubesResearch.NX
