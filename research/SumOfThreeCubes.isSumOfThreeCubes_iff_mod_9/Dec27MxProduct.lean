import Dec27MxEis
import Dec26DivideExact

/-! A complete factorization of the intermediate cubic points, including
the reduced denominator. -/
namespace ThreeCubesResearch.GUCone.Approx
open EisensteinResidual QuadraticAlgebra NormDivision SumOfThreeCubes

variable {n y w k e g u v : ℤ} {L B : Eis}

structure Product (n y : ℤ) (L B : Eis) : Prop where
  pos : 0<L.norm
  den : 0<B.norm
  level : n-y^3=L.norm*sum (L*B^3)

theorem Denom.factor (h : Denom n k w y g e u v) :
    ∃ L B : Eis, Product n y L B ∧ B.norm=e ∧ L.norm=g ∧
      L*B^3=⟨-u,v⟩ ∧ IsCoprime B (star B) ∧ IsCoprime B.norm (sum (L*B^3)) := by
  let A : Eis := ⟨-u,v⟩
  have hn : A.norm=g*e^3 := by
    rw [norm_formula]
    simp only [A]
    linear_combination h.norm
  obtain ⟨B,he,⟨L,ha⟩,hb⟩ := norm_extract h.posE
    (show e^3∣A.norm by rw [hn];exact dvd_mul_left _ _) (separate h.no_three h.unit_v)
  have hg : L.norm=g := by
    rw [ha,map_mul,map_pow,he,mul_comm] at hn
    exact mul_right_cancel₀ (pow_ne_zero 3 h.posE.ne') hn
  have hv : sum (L*B^3)=v-u := by rw [mul_comm,←ha];unfold sum A;dsimp;ring
  refine ⟨L,B,⟨hg.symm ▸ h.pos,he.symm ▸ h.posE,?_⟩,he,hg,(mul_comm _ _).trans ha.symm,hb,?_⟩
  · rw [hg,hv,h.gap]
  rw [he,hv]
  exact h.unit_gap

theorem Product.point (h : Product n y L B) :
    ∃ k w : ℤ, w+y^2=L.norm*B.norm ∧ T n k w y=0 ∧
      k=L.norm*(-(L*B^3).re-y*B.norm) := by
  let A := L*B^3
  let d := L.norm*B.norm
  let k := L.norm*(-A.re-y*B.norm)
  let w := d-y^2
  have hd : w+y^2=d := sub_add_cancel _ _
  have ha : y*d+k= -L.norm*A.re := by unfold d k;ring
  have hb : w*y+n+k=L.norm*A.im := by
    have h0 : n-y^3=L.norm*(A.re+A.im) := h.level
    unfold w k d
    linear_combination h0
  have he : A.re^2-A.re*A.im+A.im^2=L.norm*B.norm^3 := by
    rw [←norm_formula]
    unfold A
    rw [map_mul,map_pow]
  refine ⟨k,w,hd,?_,rfl⟩
  rw [T_eq]
  rw [hd,ha,hb]
  unfold d
  linear_combination -L.norm^2*he

theorem Product.scaled (h : Product n y L B) :
    (L*B^3).re^3+(B.norm*y)^3+(L*B^3).im^3=B.norm^3*n := by
  have he := sum_cubes (L*B^3)
  rw [map_mul,map_pow] at he
  linear_combination -he-B.norm^3*h.level

theorem Product.sufficient (h : Product n y L B) (hd : B.norm∣sum (L*B^3)) :
    IsSumOfThreeCubes n := by
  obtain ⟨k,w,hw,ht,_⟩ := h.point
  obtain ⟨e,u,v,hh⟩ := normalize_T ht (by rw [hw];exact (mul_pos h.pos h.den).ne')
  have he := hh.iff_one.2.mp (by rw [hw,h.level];exact mul_dvd_mul_left _ hd)
  have hs := hh.cube.1
  rw [he,one_mul,one_pow,one_mul] at hs
  exact ⟨-u,y,v,hs.symm⟩

#print axioms Denom.factor
#print axioms Product.sufficient
end ThreeCubesResearch.GUCone.Approx
