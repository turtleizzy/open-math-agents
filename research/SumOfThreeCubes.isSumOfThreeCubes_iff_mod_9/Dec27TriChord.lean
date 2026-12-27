import Dec27TriLift

/-! Secants on the cubic threefold uvw=s³−nd³ over arbitrary commutative rings. -/
namespace ThreeCubesResearch.ThreeFactors.Chord
open NormGrid

structure Row (R : Type*) where
  u : R
  v : R
  w : R
  s : R
  d : R

variable {R : Type*} [CommRing R] {n : R} {X Y : Row R}

def On (n : R) (X : Row R) : Prop := X.u*X.v*X.w=X.s^3-n*X.d^3

def L (n : R) (X Y : Row R) :=
  3*(X.s^2*Y.s-n*X.d^2*Y.d) - (Y.u*X.v*X.w+X.u*Y.v*X.w+X.u*X.v*Y.w)

def lin (t r : R) (X Y : Row R) : Row R :=
  ⟨t*X.u+r*Y.u,t*X.v+r*Y.v,t*X.w+r*Y.w,t*X.s+r*Y.s,t*X.d+r*Y.d⟩

def sec (n : R) (X Y : Row R) := lin (L n Y X) (-L n X Y) X Y

def error (X : Row R) := 3*X.u+3*X.v+X.w-6*X.s

theorem sec_error (n : R) (X Y : Row R) :
    error (sec n X Y) = L n Y X*error X - L n X Y*error Y := by
  simp only [error,sec,lin]
  ring

theorem expansion (hx : On n X) (hy : On n Y) (t r : R) :
    let T := lin t r X Y
    T.s^3-n*T.d^3-T.u*T.v*T.w = t*r*(t*L n X Y+r*L n Y X) := by
  unfold On at hx hy
  simp only [lin,L]
  linear_combination -t^3*hx-r^3*hy

theorem sec_on (hx : On n X) (hy : On n Y) : On n (sec n X Y) := by
  have h := expansion hx hy (L n Y X) (-L n X Y)
  change (sec n X Y).s^3-n*(sec n X Y).d^3-
    (sec n X Y).u*(sec n X Y).v*(sec n X Y).w = _ at h
  unfold On
  linear_combination -h

def W (X : Row R) : Vec R := ⟨X.s,-X.d,0⟩

def H (X Y : Row R) (a b : R) : Vec R := ⟨b*X.s-a*Y.s,a*Y.d-b*X.d,0⟩

theorem norm_first (hx : On n X) (hy : On n Y) :
    N n (H X Y X.u Y.u) = X.u*Y.u*(sec n X Y).u := by
  unfold On at hx hy
  simp only [N,H,sec,L,lin]
  linear_combination -Y.u^3*hx+X.u^3*hy

theorem norm_second (hx : On n X) (hy : On n Y) :
    N n (H X Y X.v Y.v) = X.v*Y.v*(sec n X Y).v := by
  unfold On at hx hy
  simp only [N,H,sec,L,lin]
  linear_combination -Y.v^3*hx+X.v^3*hy

theorem norm_third (hx : On n X) (hy : On n Y) :
    N n (H X Y X.w Y.w) = X.w*Y.w*(sec n X Y).w := by
  unfold On at hx hy
  simp only [N,H,sec,L,lin]
  linear_combination -Y.w^3*hx+X.w^3*hy

theorem product (hx : On n X) (hy : On n Y) :
    mul n (mul n (H X Y X.u Y.u) (H X Y X.v Y.v)) (H X Y X.w Y.w) =
      mul n (mul n (W X) (W Y)) (W (sec n X Y)) := by
  unfold On at hx hy
  apply Vec.ext <;> simp only [W,mul,H,sec,lin,L]
  · linear_combination (X.s^3-n*X.d^3)*hy-(Y.s^3-n*Y.d^3)*hx
  · linear_combination 3*Y.s^2*Y.d*hx-3*X.s^2*X.d*hy
  · linear_combination 3*X.s*X.d^2*hy-3*Y.s*Y.d^2*hx

#print axioms product
#print axioms norm_first
#print axioms sec_on
end ThreeCubesResearch.ThreeFactors.Chord
