import Mathlib

/-! The common point of two linear forms and the resultant of their restrictions to a quadratic graph. -/
namespace ThreeCubesResearch.IX.Span

structure L where
  x : ℤ
  y : ℤ
  deriving DecidableEq

structure Q where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def L.val (d : L) (x y : ℤ) : ℤ := d.x*x + d.y*y

def Q.val (a : Q) (x y : ℤ) : ℤ := a.x*x^2 + a.y*x*y + a.z*y^2

def graph (a : Q) (d : L) (w : Q) : ℤ := a.val w.x w.y - d.val w.x w.y*w.z

/-- The coordinates of a plane p encode p.x X + p.y Y = p.z Z. -/
def plane (p w : Q) : ℤ := p.x*w.x + p.y*w.y - p.z*w.z

def meet (p q : Q) : Q :=
  ⟨p.z*q.y-p.y*q.z, p.x*q.z-p.z*q.x, p.x*q.y-p.y*q.x⟩

theorem meet_both (p q : Q) :
    plane p (meet p q) = 0 ∧ plane q (meet p q) = 0 := by
  unfold plane meet
  constructor <;> dsimp <;> ring

/-- The binary quadratic on restricting a plane to the graph. -/
def restrict (a : Q) (d : L) (p : Q) : Q :=
  ⟨p.z*a.x - p.x*d.x, p.z*a.y - p.x*d.y - p.y*d.x, p.z*a.z - p.y*d.y⟩

theorem restrict_eval (a : Q) (d : L) (p w : Q) :
    (restrict a d p).val w.x w.y =
      p.z * graph a d w - d.val w.x w.y * plane p w := by
  simp only [Q.val, L.val, restrict, graph, plane]
  ring

def res21 (a : Q) (d : L) : ℤ := a.x*d.y^2 - a.y*d.x*d.y + a.z*d.x^2

def res22 (a b : Q) : ℤ :=
  (a.x*b.z - b.x*a.z)^2 - (a.x*b.y - b.x*a.y)*(a.y*b.z - b.y*a.z)

set_option maxHeartbeats 700000 in
theorem restrict_resultant (a : Q) (d : L) (p q : Q) :
    res22 (restrict a d p) (restrict a d q) = res21 a d * graph a d (meet p q) := by
  simp only [res21, res22, restrict, graph, meet, L.val, Q.val]
  ring

def Q.scale (c : ℤ) (a : Q) : Q := ⟨c*a.x,c*a.y,c*a.z⟩

theorem scaled_restrictions {a j k p q : Q} {d : L} {r s : ℤ}
    (hj : restrict a d p = Q.scale r j) (hk : restrict a d q = Q.scale s k) :
    r^2*s^2*res22 j k = res21 a d * graph a d (meet p q) := by
  rw [← restrict_resultant, hj, hk]
  simp only [res22, Q.scale]
  ring

theorem zero_or_base {a j k p q : Q} {d : L} {r s : ℤ}
    (hj : restrict a d p = Q.scale r j) (hk : restrict a d q = Q.scale s k)
    (hr : r ≠ 0) (hs : s ≠ 0) (ha : res21 a d ≠ 0) :
    res22 j k = 0 ↔ graph a d (meet p q) = 0 := by
  have eq := scaled_restrictions hj hk
  constructor
  · intro h
    have h0 : res21 a d * graph a d (meet p q) = 0 := by rw [← eq,h,mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left ha
  · intro h
    have h0 : r^2*s^2*res22 j k = 0 := by rw [eq,h,mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hs))

#print axioms meet_both
#print axioms restrict_eval
#print axioms restrict_resultant
#print axioms scaled_restrictions
#print axioms zero_or_base

end ThreeCubesResearch.IX.Span
