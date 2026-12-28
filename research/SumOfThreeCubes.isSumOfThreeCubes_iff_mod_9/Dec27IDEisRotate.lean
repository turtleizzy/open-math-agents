import Dec27MxProduct

/-! An Eisenstein rotation that removes a chosen denominator factor and
simultaneously changes the integral coordinate. -/

namespace ThreeCubesResearch.ID.Hesse

open EisensteinResidual QuadraticAlgebra NormDivision GUCone.Approx SumOfThreeCubes

def diff (A : Eis) : ℤ := A.re-A.im

theorem rotation (L C : Eis) :
    sum (L*C^3)=C.norm*sum (L*C)+3*C.im*diff (L*C^2) := by
  simp only [sum,diff,norm_formula,pow_succ,pow_zero,one_mul,re_mul,im_mul]
  ring

theorem conic (L C : Eis) :
    diff L * diff (L*C^2) = diff (L*C)^2 - L.norm*C.im^2 := by
  simp only [diff,norm_formula,sq,re_mul,im_mul]
  ring

variable {n y k h : ℤ} {L C B : Eis}

theorem change_iff (hn : n-y^3=h*sum (L*C^3)) :
    n-(y+k)^3=h*C.norm*sum (L*C) ↔
    k*(3*(2*y+k)^2+k^2)=12*C.im*h*diff (L*C^2) := by
  rw [rotation] at hn
  constructor
  · intro he
    linear_combination 4*hn - 4*he
  · intro he
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination 4*hn - he

theorem split_change (hr : diff L ≠ 0) (hk : k*diff L=C.im*h)
    (hs : 3*(2*diff (L*C)-(2*y+k))*(2*diff (L*C)+(2*y+k)) =
      k^2+12*L.norm*C.im^2) :
    k*(3*(2*y+k)^2+k^2)=12*C.im*h*diff (L*C^2) := by
  apply mul_left_cancel₀ hr
  rw [show diff L*(12*C.im*h*diff (L*C^2))=12*C.im*h*(diff L*diff (L*C^2)) by ring,
    conic]
  linear_combination (3*(2*y+k)^2+k^2)*hk - C.im*h*hs

/-- Remove one Eisenstein factor from the denominator, keeping the level. -/
theorem shrink (hn : Product n y L (C*B))
    (hk : k*(3*(2*y+k)^2+k^2)=12*C.im*L.norm*diff ((L*B^3)*C^2)) :
    Product n (y+k) (L*C) B := by
  have hd := hn.den
  rw [map_mul] at hd
  have hc : 0<C.norm := pos_of_mul_pos_left hd (norm_nonneg B)
  have hb : 0<B.norm := pos_of_mul_pos_right hd (norm_nonneg C)
  refine ⟨by rw [map_mul]; exact mul_pos hn.pos hc, hb, ?_⟩
  have he := hn.level
  rw [show L*(C*B)^3=(L*B^3)*C^3 by ring] at he
  rw [map_mul,show L*C*B^3=(L*B^3)*C by ring]
  exact (change_iff he).mpr hk

theorem solve (hn : Product n y L C)
    (hk : k*(3*(2*y+k)^2+k^2)=12*C.im*L.norm*diff (L*C^2)) :
    IsSumOfThreeCubes n := by
  have he := (change_iff hn.level).mpr hk
  have hs := sum_cubes (L*C)
  rw [map_mul] at hs
  exact ⟨(L*C).re,(L*C).im,y+k,by linarith only [he,hs]⟩

/-- A first product at every multiple of nine. -/
theorem nine (a : ℤ) : Product (-9*a) (-a-1) 1 (⟨a,1⟩ : Eis) := by
  constructor
  · rw [map_one]
    decide
  · rw [norm_formula]
    change 0<a^2-a*1+1^2
    nlinarith [sq_nonneg (2*a-1)]
  · simp only [map_one,one_mul,sum,pow_succ,pow_zero,re_mul,im_mul]
    ring

#print axioms rotation
#print axioms conic
#print axioms change_iff
#print axioms split_change
#print axioms shrink
#print axioms solve
#print axioms nine

end ThreeCubesResearch.ID.Hesse
