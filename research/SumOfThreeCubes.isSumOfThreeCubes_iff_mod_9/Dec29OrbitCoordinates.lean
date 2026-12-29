import Dec29OrbitFactor
import Dec26GridQuadratic

/-! The complex and real coordinates and the equation linear in the diagonal. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra

variable (a b c : Eis) (L : ℤ)

def mixed := a*c*star b
def sum := a.norm*L+(a^2*c).im
def offset := c^2*star b-b^2*star a
def pair := (⟨L,-L⟩ : Eis)*b*c+offset a b c

theorem linear :
    sum a c L=step (pair a b c L) ↔
    (a.norm+tr (b*c))*L=step (offset a b c)-(a^2*c).im := by
  have e : step (pair a b c L) = step (offset a b c)-tr (b*c)*L := by
    simp [step,pair,tr,re_mul,im_mul]
    ring
  rw [e,add_mul,sum]
  omega

theorem sum_eq :
    b.norm*sum a c L=(a*b).norm*L+(a*b*mixed a b c).im := by
  have h : a*b*mixed a b c=(b.norm:Eis)*(a^2*c) := by
    rw [NormGrid.norm_eis,mixed]
    ring
  rw [h,map_mul,sum]
  simp [im_mul]
  ring

private theorem norm_diff (x y : Eis) :
    (x-y).norm=x.norm+y.norm-tr (x*star y) := by
  simp [tr,norm_formula,re_mul,im_mul]
  ring

theorem pair_eq :
    let q := a*b
    let g := mixed a b c
    let T := tangent L q g
    a.norm*(pair a b c L).norm=c.norm*T.norm+q.norm^2-tr (T*star q*g) := by
  let T := tangent L (a*b) (mixed a b c)
  let W := a*b^2*star a
  have d : a*pair a b c L=c*T-W := by
    unfold T W tangent mixed pair offset
    ring
  have h : W.norm=(a*b).norm^2 := by
    unfold W
    simp only [map_mul,map_pow,norm_star]
    ring
  have e : c*T*star W=T*star (a*b)*mixed a b c := by
    unfold W mixed
    simp only [star_mul,star_pow,star_star]
    ring
  rw [←map_mul,d,norm_diff,h,e,map_mul _ c T]

theorem mixed_norm (iso : tr (a*b)+c.norm=0) :
    (mixed a b c).norm=step (a*b)^3-(a*b).re^3 := by
  have h : (mixed a b c).norm=(a*b).norm*c.norm := by
    simp only [mixed,map_mul,norm_star]
    ring
  rw [h,show c.norm= -tr (a*b) by omega,norm_formula]
  unfold step tr
  ring

#print axioms linear
#print axioms sum_eq
#print axioms pair_eq
#print axioms mixed_norm

end ThreeCubesResearch.FOrbit
