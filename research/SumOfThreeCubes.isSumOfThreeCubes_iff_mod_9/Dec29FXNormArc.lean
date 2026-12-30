import Dec29FXNormScale

/-! Polynomial calculations of the triple-root construction in Dec29FXNormArc. -/
namespace ThreeCubesResearch.FX.NormArc
noncomputable section

def f (c a b l R W K Y : ℝ) : ℝ :=
  c+a*W^3+3*l*((R^2-W)*Y-K*R)+b*(R^3-3*W*R)^2

def dr (b l R W K Y : ℝ) : ℝ :=
  3*l*(2*R*Y-K)+b*(6*R^5-24*W*R^3+18*W^2*R)

def drr (b l R W Y : ℝ) : ℝ :=
  6*l*Y+b*(30*R^4-72*W*R^2+18*W^2)

def drrr (b R W : ℝ) : ℝ := b*(120*R^3-144*W*R)

def dw (a b l R W Y : ℝ) : ℝ :=
  3*a*W^2-3*l*Y-6*b*R*(R^3-3*W*R)

def curve (c a b R W : ℝ) : ℝ :=
  c+(a+9*b)*W^3-36*b*W^2*R^2-3*b*W*R^4+10*b*R^6

theorem taylor (c a b l R W K Y x : ℝ) :
    f c a b l (R+x) W K Y = f c a b l R W K Y +
      dr b l R W K Y*x + drr b l R W Y/2*x^2 +
      drrr b R W/6*x^3 + b*(15*R^2-6*W)*x^4 + 6*b*R*x^5 + b*x^6 := by
  unfold f dr drr drrr
  ring

theorem triple {c a b l R W K Y : ℝ}
    (h : curve c a b R W = 0)
    (k : l*K = b*(16*W*R^3-8*R^5))
    (y : l*Y = b*(-5*R^4+12*W*R^2-3*W^2)) :
    f c a b l R W K Y = 0 ∧ dr b l R W K Y = 0 ∧
      drr b l R W Y = 0 ∧
      dw a b l R W Y = 3*(a+3*b)*W^2-18*b*W*R^2+9*b*R^4 := by
  unfold curve at h
  unfold f dr drr dw
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination h + 3*(R^2-W)*y - 3*R*k
  · linear_combination 6*R*y - 3*k
  · linear_combination 6*y
  · linear_combination -3*y

theorem perturb (c a b l R W K Y u v w : ℝ) :
    f c a b l R (W+u) (K+v) (Y+w) = f c a b l R W K Y +
      dw a b l R W Y*u - 3*l*R*v + 3*l*(R^2-W)*w +
      (3*a*W+9*b*R^2)*u^2 + a*u^3 - 3*l*u*w := by
  unfold f dw
  ring

theorem grad_slope (c a b R W x y : ℝ) :
    curve c a b (R+x) (W+y) = curve c a b R W +
      (-72*b*W^2*R-12*b*W*R^3+60*b*R^5)*x +
      (3*(a+9*b)*W^2-72*b*W*R^2-3*b*R^4)*y +
      ((a+9*b)*(3*W+y)-36*b*(R+x)^2)*y^2 +
      (-72*b*W*(2*R+x)-3*b*(4*R^3+6*R^2*x+4*R*x^2+x^3))*x*y +
      (-36*b*W^2-3*b*W*(6*R^2+4*R*x+x^2) +
        10*b*(15*R^4+20*R^3*x+15*R^2*x^2+6*R*x^3+x^4))*x^2 := by
  unfold curve
  ring

#print axioms taylor
#print axioms triple
#print axioms perturb
#print axioms grad_slope
end
end ThreeCubesResearch.FX.NormArc
