import Dec29RootBarrierFrame

/-! Project away the gradient at the rational center and retain a nonzero residue. -/
namespace ThreeCubesResearch.RootBarrier

open Stride DyadicCount FX.Mesh Seven Block

def slope (A X : Vec) (i : Fin 3) := A 0^2*X i^2-X 0^2*A i^2

structure Contact (n D : ℤ) (A X : Vec) (B : ℕ) : Prop where
  level : cube A=n*D^3
  onPlane : polar (A-D • X) A=0
  hit : (B:ℤ)∣cube X-n
  unit : IsCoprime (B:ℤ) (A 0)
  diff : IsCoprime (B:ℤ) (A 0-D*X 0)
  noncube : coeff A 0≠0

variable {n D t G m j L : ℤ} {A X : Vec} {B : ℕ}

theorem Contact.cut (h : Contact n D A X B)
    (a : (B:ℤ)∣t*A 0^2*polar (A-D • X) X) :
    (B:ℤ)∣t*coeff A 0 := by
  have e := eliminate (M:=B) (U:=A) (D:=D) (X:=X) rfl h.level h.onPlane h.hit a 0
  change (B:ℤ)∣t*A 0^2*coeff A 0*(A 0-D*X 0)^5 at e
  have g := (h.diff.pow_right (n:=5)).dvd_of_dvd_mul_right e
  rw [mul_right_comm t] at g
  exact (h.unit.pow_right (n:=2)).dvd_of_dvd_mul_right g

theorem Contact.edge (h : Contact n D A X B) (a : (B:ℤ)∣t*slope A X 1)
    (b : (B:ℤ)∣t*slope A X 2) :
    (B:ℤ)∣t*coeff A 0 := by
  apply h.cut
  let W := A-D • X
  have d : polar W A=0 := h.onPlane
  have f : t*A 0^2*polar W X=t*slope A X 1*W 1+t*slope A X 2*W 2 := by
    unfold polar slope at *
    linear_combination t*X 0^2*d
  rw [f]
  exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)

theorem Contact.nonzero (h : Contact n D A X B)
    (ne : t≠0) (small : |t| *|coeff A 0| < (B:ℤ))
    (a : (B:ℤ)∣m-t*slope A X 1) (b : (B:ℤ)∣j-t*slope A X 2) :
    m≠0 ∨ j≠0 := by
  by_contra! e
  rw [e.1,zero_sub,dvd_neg] at a
  rw [e.2,zero_sub,dvd_neg] at b
  rw [←abs_mul] at small
  exact small.not_ge (Int.le_of_dvd (abs_pos.mpr (mul_ne_zero ne h.noncube))
    ((dvd_abs _ _).mpr (h.edge a b)))

theorem Contact.moving (h : Contact n D A X B)
    (ne : t≠0) (small : |t| *|coeff A 0| < (B:ℤ))
    (a : (B:ℤ)∣m-t*slope A X 1) (b : (B:ℤ)∣j-t*slope A X 2)
    (p : 0< G) (l : |m|≤ L) (r : |j|≤ L) (bound : G*|coeff A 0| *L< (B:ℤ)) :
    ¬(B:ℤ)∣G*t*A 0^2*polar (A-D • X) X := by
  intro bad
  have d := h.cut bad
  have z (x y : ℤ) (e : (B:ℤ)∣x-t*y) (g : |x|≤ L) (nz : x≠0) : False := by
    have v : (B:ℤ)∣G*coeff A 0*x := by
      rw [show G*coeff A 0*x=G*coeff A 0*(x-t*y)+(G*t*coeff A 0)*y by ring]
      exact dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_left d _)
    have w := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (mul_ne_zero p.ne' h.noncube) nz))
      ((dvd_abs _ _).mpr v)
    rw [abs_mul,abs_mul,abs_of_pos p] at w
    exact bound.not_ge (w.trans (mul_le_mul_of_nonneg_left g (by positivity)))
  exact (h.nonzero ne small a b).elim (z _ _ a l) (z _ _ b r)

#print axioms Contact.cut
#print axioms Contact.moving

end ThreeCubesResearch.RootBarrier
