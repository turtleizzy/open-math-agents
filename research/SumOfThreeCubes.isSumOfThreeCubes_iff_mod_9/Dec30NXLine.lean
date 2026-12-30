import Dec30NXTurn

/-! A cubic pencil whose reduced linear coefficient is determined by the multiplier norm. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def center (v : Vec Eis) (X : Row) := big v*X.x+(other v*X.d).re

def coeff1 (v : Vec Eis) (X : Row) :=
  3*X.x^2*big v-v.t.norm*X.d.norm+
    X.e*((X.d*pairProd v).re-2*(X.d*pairProd v).im)
def coeff2 (v : Vec Eis) (X : Row) :=
  3*X.x*(big v)^2+X.e*(pairProd v).norm-
    v.t.norm*((X.d*pairProd v).re-2*(X.d*pairProd v).im)

theorem direction_norm (P d : Eis) (g t : ℤ) :
    (g*d+t*(-W*star P)).norm=g^2*d.norm+
      g*t*((d*P).re-2*(d*P).im)+t^2*P.norm := by
  simp [norm_formula,W,re_mul,im_mul,re_star,im_star]
  ring

theorem pencil {v : Vec Eis} (h : zeroLine v) (X : Row) (g t : ℤ) :
    value (merge g t X (step v)) =
      g^3*value X+t*(g^2*coeff1 v X+g*t*coeff2 v X+t^2*(kappa v)^3) := by
  simp only [value,merge,step,direction_norm,coeff1,coeff2]
  linear_combination t^3*near_norm h

theorem coeff1_eq {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) :
    3*(center v X)^2-kappa v*coeff1 v X=p.norm*big v := by
  have h₁ := row_plane h hb hx
  have h₂ := connect_u h X.d
  have h₃ := energy h hb hx
  have h₄ := polarized v X.d
  simp only [coeff1,center,big,trE] at h₁ h₂ h₃ ⊢
  linear_combination
    ((other v*X.d).re+(other v*X.d).im)*h₁-X.e*h₂-(v.r.norm+kappa v)*h₃+h₄

theorem coeff2_eq {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) :
    coeff2 v X=3*kappa v*center v X := by
  have h₁ := row_plane h hb hx
  have h₂ := connect_c h X.d
  simp only [coeff2,center,norm_pair,big,trE] at h₁ h₂ ⊢
  linear_combination v.r.norm*h₁-h₂

theorem pencil_value {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) (g t : ℤ) :
    kappa v*(value (merge g t X (step v))-g^3*value X) =
      t*(g^2*(3*(center v X)^2-p.norm*big v)+
        3*g*t*(kappa v)^2*center v X+t^2*(kappa v)^4) := by
  rw [pencil h]
  linear_combination -t*g^2*(coeff1_eq h hb hx)+t^2*g*kappa v*(coeff2_eq h hb hx)

theorem twin {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) {g t : ℤ} (ht : t≠0)
    (e : value (merge g t X (step v))=g^3*value X) :
    4*p.norm*big v*g^2 =
      3*(2*g*center v X+t*(kappa v)^2)^2+t^2*(kappa v)^4 := by
  have d := pencil_value h hb hx g t
  rw [e] at d
  apply mul_left_cancel₀ ht
  linear_combination 4*d

#print axioms pencil
#print axioms coeff1_eq
#print axioms coeff2_eq
#print axioms pencil_value
#print axioms twin

end ThreeCubesResearch.NX
