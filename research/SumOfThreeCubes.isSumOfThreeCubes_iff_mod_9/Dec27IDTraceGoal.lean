import Dec27IDTraceFactor
import Dec27IDTraceExtract

/-! A linear equation in the distinguished Eisenstein factor. -/
namespace ThreeCubesResearch.IDTrace
open EisensteinResidual QuadraticAlgebra

def proj (Z : Eis) := Z.re-Z.im

def radial (D : Eis) : Eis := ⟨3*D.norm*(D.re-2*D.im),3*D.norm*(2*D.re-D.im)⟩

structure Data (n x A R P : ℤ) (U C : Eis) : Prop where
  positive : 0<A
  rank : 0<P ∧ P<R
  prime : IsCoprime A R
  factor : n-x^3=A*C.norm
  base : 3*A=P-x*R
  power : U.norm=R
  image : angle P R x=U^3*C

variable {n m x A R P : ℤ} {U C D : Eis}

theorem supply (hm : 0 < m) (H : ℤ) :
    ∃ x A R P U C, Data (3*m) x A R P U C ∧
      x≡m [ZMOD 3] ∧ m∣x ∧ H< -x := by
  obtain ⟨d,P,R,x,h,hx,hx',hneg,hl⟩ := large hm H
  obtain ⟨A,B,ha,hr,he,hA,-,hB⟩ := h.factor hneg
  have hu : (angle P R x).norm=B*R^3 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination angle_norm P R x-hB
  obtain ⟨U,C,hU,hC,hZ⟩ := extract (h.Ppos.trans h.order)
    ⟨_,_,_,angle_bezout P R x⟩ hu
  rw [←hC] at he
  exact ⟨x,A,R,P,U,C,⟨ha,⟨h.Ppos,h.order⟩,hr,he,hA,hU,hZ⟩,hx,hx',hl⟩

theorem Data.align (h : Data n x A R P U C) (D : Eis) :
    proj ((U^3+radial D)*C)=1 ↔ D.norm*((D*C).re+(D*C).im)=A := by
  rw [add_mul,←h.image]
  simp only [proj,angle,radial,re_add,im_add,re_mul,im_mul]
  constructor
  · intro he
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination -he-h.base
  · intro he
    linear_combination -3*he-h.base

theorem Data.solves (h : Data n x A R P U C) (e : proj ((U^3+radial D)*C)=1) :
    x^3+(D*C).re^3+(D*C).im^3=n := by
  have hd := (h.align D).mp e
  have hf := h.factor
  rw [←hd] at hf
  have hn : (D*C).norm=D.norm*C.norm := map_mul _ _ _
  rw [norm_formula] at hn
  linear_combination -hf+((D*C).re+(D*C).im)*hn

theorem Data.primitive (h : Data n x A R P U C) (e : proj ((U^3+radial D)*C)=1) :
    IsCoprime C.re C.im ∧ IsCoprime D.norm R := by
  constructor
  · let K := U^3+radial D
    refine ⟨K.re-K.im,-K.re,?_⟩
    change proj (K*C)=1 at e
    simp only [proj,re_mul,im_mul] at e
    linear_combination e
  · exact h.prime.of_isCoprime_of_dvd_left ⟨_,((h.align D).mp e).symm⟩

#print axioms supply
#print axioms Data.align
#print axioms Data.solves
#print axioms Data.primitive
end ThreeCubesResearch.IDTrace
