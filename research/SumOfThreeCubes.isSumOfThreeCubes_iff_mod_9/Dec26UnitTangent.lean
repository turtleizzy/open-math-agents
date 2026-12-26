import Dec26DividePrimitive
import Dec26GridQuadratic

/-! Integral tangent lines on z³+N(A)=n. The pair sum remains one
explicit cubic in the line parameter. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra NormGrid

def J : Eis := ⟨1,2⟩

def step (D B : Eis) (t : ℤ) : Eis := B+(t:Eis)*J*D

def move (u : ℤ) (B : Eis) := 3*u+B.norm

def out (u : ℤ) (D B : Eis) : Eis := D+(move u B:Eis)*B

variable {D B : Eis} {u n : ℤ}

theorem tangent_exists (h : IsCoprime D.re D.im) (u : ℤ) :
    ∃ B : Eis, polar D B=3*u^2 := by
  obtain ⟨i,j,eq⟩ := h
  refine ⟨⟨(2*i+j)*u^2,(i+2*j)*u^2⟩,?_⟩
  unfold polar
  dsimp
  linear_combination 3*u^2*eq

theorem step_equation (D B : Eis) (t : ℤ) :
    polar D (step D B t) = polar D B := by
  simp [polar,step,J,re_mul,im_mul]
  ring

theorem step_sum (D B : Eis) (t : ℤ) :
    sum (step D B t) = sum B+3*(D.re-D.im)*t := by
  simp [sum,step,J,re_mul,im_mul]
  ring

theorem step_norm (D B : Eis) (t : ℤ) :
    (step D B t).norm=B.norm+3*(D.re*B.im-D.im*B.re)*t+3*D.norm*t^2 := by
  simp [step,J,norm_formula,re_mul,im_mul]
  ring

theorem norm_shift (D B : Eis) (t : ℤ) :
    (D+(t:Eis)*B).norm=D.norm+t*polar D B+t^2*B.norm := by
  simp [norm_formula,polar,re_mul,im_mul]
  ring

theorem tangent (h : polar D B=3*u^2) :
    (u-move u B)^3+(out u D B).norm=u^3+D.norm := by
  unfold out
  rw [norm_shift,h]
  unfold move
  ring

theorem family (h : polar D B=3*u^2) (e : n=u^3+D.norm) (t : ℤ) :
    n=(u-move u (step D B t))^3+(out u D (step D B t)).norm := by
  exact e.trans (tangent ((step_equation D B t).trans h)).symm

theorem cubic (D B : Eis) (u t : ℤ) :
    sum (out u D (step D B t))=sum D+
      (3*u+B.norm+3*(D.re*B.im-D.im*B.re)*t+3*D.norm*t^2)*
        (sum B+3*(D.re-D.im)*t) := by
  have he : ∀ V : Eis, sum (out u D V) = sum D + (3*u+V.norm)*sum V := by
    intro V
    simp [out,move,sum,re_mul,im_mul]
    ring
  rw [he,step_sum,step_norm]
  ring

def wedge (D B : Eis) : ℤ := D.re*B.im-D.im*B.re

theorem wedge_step (D B : Eis) (t : ℤ) :
    wedge D (step D B t)=wedge D B+2*D.norm*t := by
  simp [wedge,step,J,norm_formula,re_mul,im_mul]
  ring

theorem tangent_conic (h : polar D B=3*u^2) (e : n=u^3+D.norm) :
    3*(wedge D B)^2+4*D.norm*(u-move u B)+u^4+8*n*u=0 := by
  have g : polar D B ^2+3*(wedge D B)^2 = 4*D.norm*B.norm := by
    simp [polar,wedge,norm_formula]
    ring
  rw [h] at g
  rw [e]
  unfold move
  linear_combination g

theorem conic_vector (h : polar D B=3*u^2) :
    2*B*star D = ((3*u^2:ℤ):Eis) + J*(wedge D B:Eis) := by
  have hr : (((polar D B):Eis))=B*star D+D*star B := by
    rw [polar_cast,add_comm]
  rw [←h,hr]
  ext <;> simp [J,wedge,re_mul,im_mul,re_star,im_star] <;> ring

/-- A hit along the line, with a variable primitive divisor. -/
theorem tangent_hit {L : Eis} (h : polar D B=3*u^2) (e : n=u^3+D.norm)
    (p : Primitive L) (t : ℤ)
    (hit : sum (out u D (step D B t) * star L)=L.norm^2) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  let z := u-move u (step D B t)
  have he : n-z^3=1*(out u D (step D B t)).norm := by
    unfold z
    linear_combination family h e t
  obtain ⟨x,y,hy⟩ := (primitive_hit p he (by simpa using hit)).sound
  exact ⟨x,y,z,sub_eq_iff_eq_add.mp hy⟩

#print axioms tangent_exists
#print axioms family
#print axioms cubic
#print axioms wedge_step
#print axioms tangent_conic
#print axioms conic_vector
#print axioms tangent_hit

end ThreeCubesResearch.NormDivision
