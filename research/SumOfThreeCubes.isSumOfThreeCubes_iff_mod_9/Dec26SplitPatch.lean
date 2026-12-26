import Dec26Complements

/-! At every split prime the smooth Fermat boundary has a point
distinguished by the cubic power test after any fixed rotation. -/

namespace ThreeCubesResearch.CubicPatch
open EisensteinResidual CubicJacobi PrimeImage CubicPower TripleReciprocity

def Detect (p k : ℕ) (x y : ZMod p) :=
  ∃ (F : Type) (_ : Field F) (g : ZMod p →+* F) (w : F),
    w^3=1 ∧ w≠1 ∧ (w^k*(g x+w*g y))^(exponentAt p) ≠
      ((w^2)^k*(g x+w^2*g y))^(exponentAt p)

def Boundary (p k : ℕ) :=
  ∃ x y z : ZMod p, x^3+y^3+z^3=0 ∧ x^2-x*y+y^2≠0 ∧ Detect p k x y

variable {p : ℕ} [hp : Fact p.Prime]

section Field
variable {K : Type*} [Field K] {w : K}

lemma conjugate_distinct (h3 : w^3=1) (hw : w≠1) : w≠w^2 := by
  have nw : w≠0 := by intro e; rw [e] at h3; norm_num at h3
  intro h
  exact hw (mul_left_cancel₀ nw (by rw [←sq,←h,mul_one]))

lemma norm_eval (h3 : w^3=1) (hw : w≠1) (a b : K) :
    (a+w*b)*(a+w^2*b)=a^2-a*b+b^2 := by
  linear_combination b^2*h3 + a*b*CubicFrobenius.third h3 hw

lemma linear_eval (h3 : w^3=1) (hw : w≠1) (a b : K) :
    a+b= -w*(a+w*b)-w^2*(a+w^2*b) := by
  linear_combination (a+b)*CubicFrobenius.third h3 hw + w*b*h3

lemma solve_eval (h3 : w^3=1) (hw : w≠1) (r : K) :
    ∃ x y : K, x+w*y= -w*r ∧ x+w^2*y=1 ∧ x^3+y^3=r*(1-r) := by
  let y := (-w*r-1)/(w-w^2)
  have hy : -w*r-1=(w-w^2)*y := (mul_div_cancel₀ _ (sub_ne_zero.mpr (conjugate_distinct h3 hw))).symm
  let x := 1-w^2*y
  have h : x+w*y= -w*r := by unfold x;linear_combination -hy
  have e : x+w^2*y=1 := by unfold x;ring
  refine ⟨x,y,h,e,?_⟩
  calc
    x^3+y^3 = (x+y)*(x^2-x*y+y^2) := by ring
    _ = _ := by
      rw [linear_eval h3 hw,←norm_eval h3 hw,h,e]
      linear_combination r*(1-r)*h3

end Field

theorem split_boundary (sp : p%3=1) (k : ℕ) : Boundary p k := by
  let h := (p-1)/3
  have p2 := hp.out.two_le
  let : NeZero (p-1) := ⟨by omega⟩
  obtain ⟨g,hg⟩ := field_generator p
  let w := g^h
  have hw : IsPrimitiveRoot w 3 := hg.pow (by omega) (by unfold h;omega)
  have nw := (hw.isUnit (by decide)).ne_zero
  have ne := hw.ne_one (by decide)
  have h3 := hw.pow_eq_one
  let c := (w^k*(-w))^h/((w^2)^k)^h
  obtain ⟨r,u,nr,_,hu,hc⟩ := complements sp c
  obtain ⟨x,y,hx,hy,he⟩ := solve_eval h3 ne r
  refine ⟨x,y,-u,by linear_combination he-hu,?_,ZMod p,inferInstance,RingHom.id _,w,h3,ne,?_⟩
  · rw [←norm_eval h3 ne,hx,hy,mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr nw) nr
  simp only [RingHom.id_apply,exponentAt,if_pos sp,hx,hy,mul_one]
  intro e
  apply hc
  dsimp only [c]
  rw [div_mul_eq_mul_div,←mul_pow,mul_assoc, e,div_self (by positivity)]

#print axioms split_boundary
end ThreeCubesResearch.CubicPatch
