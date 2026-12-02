module

public import RamifiedVertical
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedVerticalLift

@[expose] public def base {R : Type*} [CommRing R] (m : R) : R := m^4+3*m^3+9*m^2+27*m+81
@[expose] public def seed {R : Type*} [CommRing R] (a d : R) : R := 243*d^2+2*a^2
@[expose] public def gain {R : Type*} [CommRing R] (a d j : R) : R := 64*a^6*d^2*j^5
@[expose] public def level {R : Type*} [CommRing R] (g t : R) : R := 3+g*t^6
@[expose] public def axis {R : Type*} [CommRing R] (a j t : R) : R := 2*a*j*t
@[expose] public def top {R : Type*} [CommRing R] (a d j t m : R) : R :=
  a-32*a^5*d^4*j^5*t^6*base m
@[expose] public def side {R : Type*} [CommRing R] (a d j t m : R) : R :=
  16*a^4*d^2*j^4*t^5*(2*a^2-d^2*m*base m)

public theorem relations (a d j g t m l T A : ℤ) (hj : j=seed a d)
    (hg : g=gain a d j) (hm : m=level g t) (hl : l=axis a j t)
    (hT : T=top a d j t m) (hA : A=side a d j t m) :
    j*(m-3)=d^2*l^6 ∧ 2*a*T=j-d^2*m^5 ∧ l*A=m*T-3*a := by
  have H : m-3=64*a^6*d^2*j^5*t^6 := by rw [hm,hg]; unfold level gain; ring
  have fact : m^5-243=(m-3)*base m := by unfold base; ring
  refine ⟨?_,?_,?_⟩
  · rw [H,hl]; unfold axis; ring
  · rw [hT]; unfold top
    unfold seed at hj
    linear_combination d^2 * (H * base m) + d^2 * fact - hj
  · rw [hT,hA,hl]; unfold top side axis
    linear_combination -a * H

public theorem four_identity (u d a j m l T A : ℤ) (ha : a=2*u-9*d)
    (hj : j=seed a d) (h0 : j*(m-3)=d^2*l^6) (h1 : 2*a*T=j-d^2*m^5)
    (h2 : l*A=m*T-3*a) :
    (3*d*m^2+T)^3+(3*d*m^2-T)^3+(-3*d*l^2+A)^3+(-3*d*l^2-A)^3 =
      216*(3*d*(u^2-9*d*u+81*d^2)) := by
  calc
    _ = 54*d^3*(m^6-l^6)+18*d*((m*T)^2-(l*A)^2) := by ring
    _ = 54*d*(d^2*m^6-d^2*l^6)+54*d*m*(2*a*T)-162*d*a^2 := by rw [h2];ring
    _ = 162*d*(j-a^2) := by rw [← h0,h1];ring
    _ = _ := by rw [hj,ha]; unfold seed;ring

@[expose] public def ternary {R : Type*} [CommRing R] (b : R) : R :=
  2*b+15*b^2+60*b^3+135*b^4+162*b^5+81*b^6
@[expose] public def fifth {R : Type*} [CommRing R] (m n : R) : R :=
  m^4+m^3*n+m^2*n^2+m*n^3+n^4
@[expose] public def factor {R : Type*} [CommRing R] (s a d j m n : R) : R :=
  16*s*a^5*d^4*j^5*fifth m n-96*a^6*d^3*j^5*(m+n)

public theorem level_difference (g b : ℤ) :
    level g (1+3*b) - level g 1 = 9*g*ternary b := by unfold level ternary;ring

/-- The numerator in the first pair yields this integer quintic for a prescribed W. -/
public theorem quintic (s a d j m T W : ℤ) (hs : s^2=1) (hT : 2*a*T=j-d^2*m^5)
    (hw : -6*W=3*d*m^2+s*T) :
    d^2*m^5-6*s*a*d*m^2-12*s*a*W-j=0 := by
  linear_combination 2*s*a*hw + hT + 2*a*T*(hs)

public theorem difference (a d j g b s m n T U W V : ℤ) (ha : a ≠ 0)
    (hg : g=gain a d j) (hm : m-n=9*g*ternary b)
    (hT : 2*a*T=j-d^2*m^5) (hU : 2*a*U=j-d^2*n^5)
    (hW : -6*W=3*d*m^2+s*T) (hV : -6*V=3*d*n^2+s*U) :
    W-V=3*ternary b*factor s a d j m n := by
  have h5 : m^5-n^5=(m-n)*fifth m n := by unfold fifth;ring
  have h3 : m^2-n^2=(m-n)*(m+n) := by ring
  have H : 12*a*(W-V)=s*d^2*(m^5-n^5)-6*a*d*(m^2-n^2) := by
    linear_combination -2*a*hW+2*a*hV-s*hT+s*hU
  rw [h5,h3,hm,hg] at H
  unfold gain at H
  apply (mul_left_cancel₀ (show 12*a≠0 by exact mul_ne_zero (by decide) ha))
  unfold factor
  linear_combination H

end ThreeCubesResearch.RamifiedVerticalLift
