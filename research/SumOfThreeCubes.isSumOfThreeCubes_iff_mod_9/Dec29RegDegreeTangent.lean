import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! First variation and the two-form test at a smooth point of a normalized Fermat surface. -/
namespace ThreeCubesResearch.RegDegree

variable {R : Type*} [CommRing R]

abbrev Tri (R : Type*) := R × R × R

def cube (x : Tri R) := x.1^3+x.2.1^3+x.2.2^3

def line (x y : Tri R) := x.1^2*y.1+x.2.1^2*y.2.1+x.2.2^2*y.2.2

def displace (x y : Tri R) (t : R) : Tri R :=
  (x.1+t*y.1,x.2.1+t*y.2.1,x.2.2+t*y.2.2)

def push {S : Type*} [CommRing S] (f : R →+* S) (x : Tri R) : Tri S :=
  (f x.1,f x.2.1,f x.2.2)

def det (x a b : Tri R) :=
  x.1*(a.2.1*b.2.2-a.2.2*b.2.1) +
  x.2.1*(a.2.2*b.1-a.1*b.2.2) +
  x.2.2*(a.1*b.2.1-a.2.1*b.1)

variable {K : Type*} [Field K]

theorem linearize [IsDomain R] {x w : Tri R} {t : R} (ht : t≠0)
    (h : cube (displace x w t) = cube x)
    (f : R →+* K) (hf : f t=0) (hp : (3:K)≠0) :
    line (push f x) (push f w)=0 := by
  have eq : 3*line x w + 3*t*line w x + t^2*cube w=0 := by
    apply mul_left_cancel₀ ht
    simp only [cube,line,displace] at h ⊢
    linear_combination h
  have hh := congrArg f eq
  apply (mul_eq_zero.mp (show 3*line (push f x) (push f w)=0 from ?_)).resolve_left hp
  simpa [push,line,hf,map_ofNat] using hh

theorem tangent_det {x a b w : Tri K} (h : cube x=1)
    (ha : line x a=0) (hb : line x b=0) (hw : line x w=0) :
    det w a b=0 := by
  unfold cube at h
  unfold line at *
  have o : (x.1^2,x.2.1^2,x.2.2^2) ≠ ((0,0,0) : Tri K) := by
    intro hz
    simp at hz
    simp [hz.1,hz.2.1,hz.2.2] at h
  have hh : x.1^2*det w a b=0 := by
    unfold det
    linear_combination (a.2.1*b.2.2-a.2.2*b.2.1)*hw + (b.2.1*w.2.2-b.2.2*w.2.1)*ha + (w.2.1*a.2.2-w.2.2*a.2.1)*hb
  have hi : x.2.1^2*det w a b=0 := by
    unfold det
    linear_combination (a.2.2*b.1-a.1*b.2.2)*hw + (b.2.2*w.1-b.1*w.2.2)*ha + (w.2.2*a.1-w.1*a.2.2)*hb
  have hj : x.2.2^2*det w a b=0 := by
    unfold det
    linear_combination (a.1*b.2.1-a.2.1*b.1)*hw + (b.1*w.2.1-b.2.1*w.1)*ha + (w.1*a.2.1-w.2.1*a.1)*hb
  by_contra hn
  exact o (by rw [(mul_eq_zero.mp hh).resolve_right hn,(mul_eq_zero.mp hi).resolve_right hn,(mul_eq_zero.mp hj).resolve_right hn])

theorem first_minor {x a b w : Tri K}
    (hd : det x a b ≠ 0) (hw : det w a b=0)
    (h1 : det x a w=0) (h2 : det x w b=0) : w.1=0 := by
  apply mul_left_cancel₀ hd
  unfold det
  unfold det at hw h1 h2
  linear_combination x.1*hw + a.1*h2 + b.1*h1

theorem separate {x a b w : Tri K} (h : cube x=1)
    (ha : line x a=0) (hb : line x b=0) (hw : line x w=0)
    (hd : det x a b ≠ 0) (h1 : det x a w=0) (h2 : det x w b=0) :
    w=(0,0,0) := by
  have hh := tangent_det h ha hb hw
  have h0 := first_minor hd hh h1 h2
  have hi : w.2.1=0 := by
    apply mul_left_cancel₀ hd
    unfold det
    unfold det at hh h1 h2
    linear_combination x.2.1*hh + a.2.1*h2 + b.2.1*h1
  have hj : w.2.2=0 := by
    apply mul_left_cancel₀ hd
    unfold det
    unfold det at hh h1 h2
    linear_combination x.2.2*hh + a.2.2*h2 + b.2.2*h1
  exact Prod.ext h0 (Prod.ext hi hj)

#print axioms separate
#print axioms linearize
#print axioms first_minor

end ThreeCubesResearch.RegDegree
