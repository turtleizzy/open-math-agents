import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The determinant estimate for the norm form x³ + 7y³ on prime-square levels. -/

namespace ThreeCubesResearch.Dec26DTRConic

structure V where
  x : ℤ
  y : ℤ
  z : ℤ

def det (u v w : V) : ℤ :=
  u.x * (v.y * w.z - v.z * w.y) +
  u.y * (v.z * w.x - v.x * w.z) +
  u.z * (v.x * w.y - v.y * w.x)

def dot (u v : V) : ℤ := u.x*v.x + u.y*v.y + u.z*v.z

def mix (u v : V) (t q : ℤ) : V :=
  ⟨t*u.x + q*v.x, t*u.y + q*v.y, t*u.z + q*v.z⟩

def norm (a : V) : ℤ := a.x^3 + 7*a.y^3 + 49*a.z^3 - 21*a.x*a.y*a.z

def mul (a b : V) : V :=
  ⟨a.x*b.x + 7*(a.y*b.z + a.z*b.y),
   a.x*b.y + a.y*b.x + 7*a.z*b.z,
   a.x*b.z + a.y*b.y + a.z*b.x⟩

/-- In the basis 1, β, β² with β³ = 7, this is the coefficient of β² in a*u². -/
def conic (a u : V) : ℤ := (mul a (mul u u)).z

def normal (a u : V) : V :=
  ⟨a.z*u.x + a.y*u.y + a.x*u.z,
   a.y*u.x + a.x*u.y + 7*a.z*u.z,
   a.x*u.x + 7*a.z*u.y + 7*a.y*u.z⟩

theorem polar (a u : V) : dot (normal a u) u = conic a u := by
  unfold conic dot normal mul
  ring

theorem matrix_det (a : V) :
    det ⟨a.z, a.y, a.x⟩ ⟨a.y, a.x, 7*a.z⟩ ⟨a.x, 7*a.z, 7*a.y⟩ = -norm a := by
  unfold det norm
  ring

theorem lift_tangent {a u v : V} {q t : ℤ} (hp : Prime q) (hu : conic a u = 0)
    (hv : conic a (mix u v t q) = 0) (ht : ¬ q ∣ 2*t) :
    q ∣ dot (normal a u) v := by
  have expand : conic a (mix u v t q) =
      t^2*conic a u + q*(2*t*dot (normal a u) v + q*conic a v) := by
    unfold conic dot normal mix mul
    ring
  rw [hu, hv, mul_zero, zero_add] at expand
  have h := (mul_eq_zero.mp expand.symm).resolve_left hp.ne_zero
  exact (hp.dvd_or_dvd (show q ∣ 2*t*dot (normal a u) v from
    ⟨-conic a v, by linear_combination h⟩)).resolve_left ht

theorem common_tangent {u v w b d : V} {q : ℤ} (hp : Prime q)
    (hd : ¬ q ∣ dot b d) (hu : q ∣ dot b u) (hv : q ∣ dot b v)
    (hw : q ∣ dot b w) : q ∣ det u v w := by
  have ident : dot b d * det u v w =
      dot b u * det d v w + dot b v * det u d w + dot b w * det u v d := by
    unfold dot det
    ring
  refine (hp.dvd_or_dvd (show q ∣ dot b d * det u v w from ?_)).resolve_left hd
  rw [ident]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _))
    (dvd_mul_of_dvd_left hw _)

/-- Three conic points in one smooth projective residue class have determinant
divisible by q³. The witness d says the polar linear form is nonzero modulo q. -/
theorem determinant_divisibility {a u v w d : V} {q t s : ℤ}
    (hp : Prime q) (hd : ¬ q ∣ dot (normal a u) d)
    (hu : conic a u = 0) (hv : conic a (mix u v t q) = 0)
    (hw : conic a (mix u w s q) = 0) (ht : ¬ q ∣ 2*t) (hs : ¬ q ∣ 2*s) :
    q^3 ∣ det u (mix u v t q) (mix u w s q) := by
  have hdet : det u (mix u v t q) (mix u w s q) = q^2 * det u v w := by
    unfold det mix
    ring
  obtain ⟨k,hk⟩ := common_tangent hp hd (by rw [polar,hu]; exact dvd_zero q)
    (lift_tangent hp hu hv ht) (lift_tangent hp hu hw hs)
  refine ⟨k, ?_⟩
  rw [hdet,hk]
  ring

theorem vanish_of_small {q D : ℤ} (hd : q^3 ∣ D) (hh : |D| < q^3) : D = 0 := by
  by_contra hn
  exact (not_le.mpr hh) (Int.le_of_dvd (abs_pos.mpr hn) (by simpa only [dvd_abs] using hd))

#print axioms polar
#print axioms matrix_det
#print axioms lift_tangent
#print axioms common_tangent
#print axioms determinant_divisibility
#print axioms vanish_of_small

end ThreeCubesResearch.Dec26DTRConic
