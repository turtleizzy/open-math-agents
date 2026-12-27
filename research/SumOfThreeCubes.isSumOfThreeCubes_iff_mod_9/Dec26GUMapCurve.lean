import Dec26GUMap
import Mathlib.Tactic.FieldSimp

/-! Two descriptions of the second input of the product map.
Keeping the first input's last coordinate fixed gives a Mordell curve.
Keeping the slope parameter fixed gives a rational conic whose parameter
splits the auxiliary level into two cubic factors. -/

namespace ThreeCubesResearch.GUMap

def mordell (n u X V : ℚ) := V^2-4*X^3-n^2*(n-u^3)^2
def rhs (n u b X : ℚ) := 2*X*(X-n*u)*b+n*(n*(n-u^3)+2*u^2*X)
def lhs (n u b Y : ℚ) := n*(Y+n-2*u^2*b+u*b^2)

variable {n u b Y X V : ℚ}

theorem comparison (hn : n ≠ 0)
    (hx : lhs n u b Y = 2*X*b^2)
    (hv : n*V = rhs n u b X) :
    b^2 * mordell n u X V = X*(X-n*u)*quartic n u b Y := by
  have h := congrArg (· ^ 2) hv
  have k := congrArg (fun t => (t-n*(n-2*u^2*b+u*b^2))^2) hx
  unfold lhs at k
  unfold rhs at h
  unfold mordell quartic
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination b^2*h-X*(X-n*u)*k

theorem to_mordell (hn : n≠0) (hb : b≠0) (h : quartic n u b Y=0) :
    let x := lhs n u b Y / (2*b^2)
    let v := rhs n u b x / n
    mordell n u x v = 0 := by
  intro x v
  have hx : lhs n u b Y = 2*x*b^2 := by unfold x; field_simp
  have hv : n*v = rhs n u b x := by unfold v; field_simp
  have k := comparison hn hx hv
  rw [h,mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (pow_ne_zero 2 hb)

theorem from_mordell (hn : n≠0) (hx : X≠0) (hu : X-n*u≠0)
    (h : mordell n u X V = 0) :
    let t := n*(V-n*(n-u^3)-2*u^2*X)/(2*X*(X-n*u))
    let y := 2*X*t^2/n-n+2*u^2*t-u*t^2
    quartic n u t y = 0 := by
  intro t y
  have ht : n*V = rhs n u t X := by
    unfold rhs t
    field_simp
    ring
  have hy : lhs n u t y = 2*X*t^2 := by
    unfold lhs y
    field_simp
    ring
  have k := comparison hn hy ht
  rw [h,mul_zero] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (mul_ne_zero hx hu)

theorem mordell_section (n u : ℚ) : mordell n u (n*u) (n*(n+u^3))=0 := by
  unfold mordell
  ring

variable {R : Type*} [CommRing R]

def T (n b r : R) : R := r^2-b^2*r+b*n
def U (n b r : R) : R := b*(T n b r)-(n-b^3)*r
def W (n b r : R) : R := (n-b^3)*(T n b r-(2*r-b^2)*r)

theorem conic (n b r : R) :
    (W n b r)^2 + 3*(n*T n b r-U n b r*b^2)^2 =
      4*(n-b^3)*(n*(T n b r)^2-(U n b r)^2*b) := by
  unfold W U T
  ring

theorem split (n b r : R) :
    n*(T n b r)^3 - (U n b r)^3 =
      (n-b^3)*(r^3+n^2)*(r^3+b^3*n) := by
  unfold U T
  ring

theorem conic_input (n b r : ℚ) (ht : T n b r≠0) :
    quartic n (U n b r/T n b r) b (W n b r/T n b r)=0 := by
  unfold quartic
  field_simp
  linear_combination conic n b r

#print axioms to_mordell
#print axioms from_mordell
#print axioms mordell_section
#print axioms split
#print axioms conic_input

end ThreeCubesResearch.GUMap
