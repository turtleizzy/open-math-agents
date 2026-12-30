import Dec30QCKitTransfer

/-! Squared linear forms on a secant give quadratic rows in a pure cubic variable. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def sec (a b n D E C : ℤ) : Vec := ![E*a-C*b,n*D^2*b,-n*D*a]

def sq (w : Vec) (u : ℤ) : Vec :=
  ![w 0^2 + 2*u*w 1*w 2, 2*w 0*w 1+u*w 2^2, w 1^2+2*w 0*w 2]

def raw (A B : Vec) (n D E C U c : ℤ) : Rows :=
  fun i => sq (sec (A i) (B i) n D E C) (U^3*c)

def dilate (U : ℤ) (R : Rows) : Rows :=
  fun i => ![R i 0, U*R i 1, U^2*R i 2]

theorem disc_dilate (U : ℤ) (R : Rows) : disc (dilate U R) = U^3 * disc R := by
  simp [disc,det,cross,dot,dilate];ring

theorem eval_sq (w : Vec) {q : ℕ} {c t : ℤ} (U : ℤ) (h : (q:ℤ) ∣ t^3-c) :
    (q:ℤ) ∣ val (sq w (U^3*c)) (U*t) - val w (U*t)^2 := by
  rw [show val (sq w (U^3*c)) (U*t) - val w (U*t)^2 =
    -(2*w 1*w 2+U*t*w 2^2)*U^3*(t^3-c) by simp [val,sq];ring]
  exact dvd_mul_of_dvd_right h _

theorem eval_dilate (R : Rows) (i : Fin 3) (U t : ℤ) :
    val (dilate U R i) t = val (R i) (U*t) := by
  simp [val,dilate];ring

def special (n D : ℤ) (A : Vec) := 2*(A 2)^2*n^3*D^6*(A 0+A 1)^4

theorem disc_zero {m : ℕ} (A B : Vec) (n D E C U c : ℤ)
    (be : (B 0:ZMod m) = 1) (bf : (B 1:ZMod m) = -1) (bg : (B 2:ZMod m) = 0)
    (he : (E:ZMod m) = (A 0:ZMod m)+A 1)
    (hc : (C:ZMod m) = (A 0:ZMod m)^2-(A 1:ZMod m)^2)
    (hu : (U:ZMod m) = 0) :
    disc (raw A B n D E C U c) ≡ special n D A [ZMOD (m:ℤ)] := by
  rw [←ZMod.intCast_eq_intCast_iff]
  simp [disc,det,dot,cross,raw,sq,sec,special,be,bf,bg,he,hc,hu]
  ring

#print axioms disc_zero
#print axioms eval_sq

end Kit

end ThreeCubesResearch.QC
