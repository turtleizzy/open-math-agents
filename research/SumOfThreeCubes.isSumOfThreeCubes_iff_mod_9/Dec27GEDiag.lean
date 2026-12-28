import Dec27GEMixed
import Mathlib.RingTheory.Coprime.Basic

/-! Integral diagonalization on a mixed plane from reciprocal twists. -/

namespace ThreeCubesResearch.Dec27GE.Mixed.Diag

variable {R : Type*} [CommRing R]

def delta (a c D q : R) := D*a^3*q^3-c^3
def X (a b c d q r s : R) := a^2*d*q*r+b*c^2*s
def Y (a b c d q r s : R) := b^2*c*q*r+a*d^2*s
def Z (a b c d D q r s : R) := -(c*d*r+a*b*D*q^2*s)
def L (a b c d x y : R) := a*d^2*x-b*c^2*y
def T (a b c d x y : R) := a^2*d*y-b^2*c*x

variable {a b c d D q : R} (h : a^3+b^3=D) (k : c^3+d^3=D^2*q^3)

include h k in
theorem delta_right : delta a c D q = d^3-D*b^3*q^3 := by
  unfold delta
  linear_combination D*q^3*h-k

include h k in
theorem det : (a*d)^3-(b*c)^3 = D*delta a c D q := by
  unfold delta
  linear_combination a^3*k - c^3*h

include h k in
theorem plane (r s : R) :
    cut a b c d (D*q) (X a b c d q r s) (Y a b c d q r s) (Z a b c d D q r s) = 0 := by
  unfold cut X Y Z
  linear_combination c*d*q*r*h+a*b*s*k

include h k in
theorem diagonal (r s : R) :
    level (X a b c d q r s) (Y a b c d q r s) (Z a b c d D q r s) =
      (delta a c D q)^2*(r^3+D*s^3) := by
  have hd : d^3=D^2*q^3-c^3 := by linear_combination k
  have hb : b^3=D-a^3 := by linear_combination h
  have e : (a^3)^2*d^3*q^3+(b^3)^2*c^3*q^3-c^3*d^3=(delta a c D q)^2 := by
    rw [hd,hb]
    unfold delta
    ring
  have f : b^3*(c^3)^2+a^3*(d^3)^2-a^3*b^3*D^3*q^6=D*(delta a c D q)^2 := by
    rw [hd,hb]
    unfold delta
    ring
  unfold level X Y Z
  linear_combination r^3*e+s^3*f+3*a*b*c^2*d^2*q^2*r^2*s*h+3*a^2*b^2*c*d*q*r*s^2*k

include h k in
theorem inverse (x y r s : R) (hl : L a b c d x y=D*q*r) (ht : T a b c d x y=D*s) :
    D * (X a b c d q r s-delta a c D q*x)=0 ∧
    D * (Y a b c d q r s-delta a c D q*y)=0 := by
  have e := det h k
  unfold X Y
  unfold L at hl
  unfold T at ht
  constructor
  · linear_combination x*e-a^2*d*hl-b*c^2*ht
  · linear_combination y*e-b^2*c*hl-a*d^2*ht

include h k in
theorem integral (u v : R) (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (w : R) (hw : cut a b c d (D*q) u v w=0) :
    ∃ r s : R, L a b c d u v=D*q*r ∧ T a b c d u v=D*s := by
  obtain ⟨i,j,hij⟩ := hab
  obtain ⟨l,m,hlm⟩ := hcd
  unfold cut at hw
  have lc : c*L a b c d u v=D*q*(-d^2*w-b*D*q^2*v) := by
    unfold L
    linear_combination d^2*hw-b*v*k
  have ld : d*L a b c d u v=D*q*(c^2*w+a*D*q^2*u) := by
    unfold L
    linear_combination a*u*k-c^2*hw
  have ta : a*T a b c d u v=D*(d*v+b^2*q*w) := by
    unfold T
    linear_combination d*v*h-b^2*hw
  have tb : b*T a b c d u v=D*(-a^2*q*w-c*u) := by
    unfold T
    linear_combination a^2*hw-c*u*h
  refine ⟨l*(-d^2*w-b*D*q^2*v)+m*(c^2*w+a*D*q^2*u),
    i*(d*v+b^2*q*w)+j*(-a^2*q*w-c*u),?_,?_⟩
  · linear_combination l*lc+m*ld-L a b c d u v*hlm
  · linear_combination i*ta+j*tb-T a b c d u v*hij

variable [IsDomain R]

include h k in
theorem recover {x y z : R} (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hD : D≠0) (hq : q≠0) (hp : cut a b c d (D*q) x y z=0) :
    ∃ r s : R, X a b c d q r s=delta a c D q*x ∧
      Y a b c d q r s=delta a c D q*y ∧ Z a b c d D q r s=delta a c D q*z := by
  obtain ⟨r,s,hl,ht⟩ := integral h k x y hab hcd z hp
  obtain ⟨ex,ey⟩ := inverse h k x y r s hl ht
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left hD)
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp ey).resolve_left hD)
  refine ⟨r,s,hx,hy,?_⟩
  have e := plane h k r s
  unfold cut at hp e
  apply mul_left_cancel₀ (mul_ne_zero hD hq)
  linear_combination e-(delta a c D q)*hp-a*c*hx-b*d*hy

include h k in
theorem criterion (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hD : D≠0) (hq : q≠0) (he : delta a c D q≠0) (m : R) :
    (∃ x y z : R, cut a b c d (D*q) x y z=0 ∧ level x y z=m) ↔
      ∃ r s : R, r^3+D*s^3=m*delta a c D q ∧
        delta a c D q ∣ X a b c d q r s ∧ delta a c D q ∣ Y a b c d q r s ∧
        delta a c D q ∣ Z a b c d D q r s := by
  constructor
  · rintro ⟨x,y,z,hp,hm⟩
    obtain ⟨r,s,hx,hy,hz⟩ := recover h k hab hcd hD hq hp
    refine ⟨r,s,?_,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    have e := diagonal h k r s
    rw [hx,hy,hz] at e
    unfold level at e hm
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    linear_combination (delta a c D q)^3*hm-e
  · rintro ⟨r,s,hs,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    refine ⟨x,y,z,?_,?_⟩
    · have e := plane h k r s
      rw [hx,hy,hz] at e
      unfold cut at e ⊢
      apply mul_left_cancel₀ he
      linear_combination e
    · have e := diagonal h k r s
      rw [hx,hy,hz,hs] at e
      unfold level at e ⊢
      apply mul_left_cancel₀ (pow_ne_zero 3 he)
      linear_combination e

include h k in
theorem one (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hD : D≠0) (hq : q≠0) (he : delta a c D q≠0)
    (hu : IsCoprime (delta a c D q) (a^2*d*q))
    (hv : IsCoprime (delta a c D q) (D*q)) (m : R) :
    (∃ x y z : R, cut a b c d (D*q) x y z=0 ∧ level x y z=m) ↔
      ∃ r s : R, r^3+D*s^3=m*delta a c D q ∧
        delta a c D q ∣ X a b c d q r s := by
  rw [criterion h k hab hcd hD hq he m]
  constructor
  · rintro ⟨r,s,hm,hx,_,_⟩
    exact ⟨r,s,hm,hx⟩
  · rintro ⟨r,s,hm,⟨x,hx⟩⟩
    have hy : delta a c D q ∣ Y a b c d q r s := by
      apply hu.dvd_of_dvd_mul_left
      refine ⟨b^2*c*q*x+D*q*s,?_⟩
      unfold X at hx
      unfold Y
      linear_combination b^2*c*q*hx+q*s*det h k
    obtain ⟨y,hy⟩ := hy
    refine ⟨r,s,hm,⟨x,hx⟩,⟨y,hy⟩,?_⟩
    apply hv.dvd_of_dvd_mul_left
    refine ⟨-(a*c*x+b*d*y),?_⟩
    have hp := plane h k r s
    unfold cut at hp
    linear_combination hp-a*c*hx-b*d*hy

end ThreeCubesResearch.Dec27GE.Mixed.Diag

#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.one

#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.recover
#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.criterion

#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.delta_right
#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.det
#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.plane
#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.diagonal
#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.inverse
#print axioms ThreeCubesResearch.Dec27GE.Mixed.Diag.integral
