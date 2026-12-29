import Mathlib

/-! Three lifts with small coordinates satisfy the scalar affine law. -/
namespace ThreeCubesResearch.ICN.Center

structure Lift (B r s : ℤ) where
  x : ℤ
  y : ℤ
  z : ℤ
  hy : B ∣ y - r*x
  hz : B ∣ z - s*x

namespace Lift

variable {B r s R K : ℤ} (u v w : Lift B r s)

def Small (R K : ℤ) := |u.x| ≤ R ∧ |u.y| ≤ R ∧ |u.z| ≤ K

def area := u.x*v.y - u.y*v.x
def det := area u v*w.z + area v w*u.z + area w u*v.z

theorem det_dvd : B^2 ∣ det u v w := by
  obtain ⟨a,ha⟩ := u.hy
  obtain ⟨b,hb⟩ := u.hz
  obtain ⟨c,hc⟩ := v.hy
  obtain ⟨d,hd⟩ := v.hz
  obtain ⟨e,he⟩ := w.hy
  obtain ⟨f,hf⟩ := w.hz
  use u.x*(c*f-d*e)+v.x*(e*b-f*a)+w.x*(a*d-b*c)
  unfold det area
  rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb,
    sub_eq_iff_eq_add.mp hc,sub_eq_iff_eq_add.mp hd,
    sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hf]
  ring

theorem area_small (u₀ : Small u R K) (v₀ : Small v R K) : |area u v| ≤ 2*R^2 := by
  unfold area
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h := (abs_nonneg _).trans u₀.1
  have a := mul_le_mul u₀.1 v₀.2.1 (abs_nonneg _) h
  have b := mul_le_mul u₀.2.1 v₀.1 (abs_nonneg _) h
  nlinarith

theorem vanish (u₀ : Small u R K) (v₀ : Small v R K) (w₀ : Small w R K)
    (bd : 6*R^2*K < B^2) : det u v w = 0 := by
  by_contra ne
  have low := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr (det_dvd u v w))
  have bnd : |det u v w| ≤ 6*R^2*K := by
    unfold det
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    have i := mul_le_mul (area_small u v u₀ v₀) w₀.2.2 (abs_nonneg _) (by positivity)
    have j := mul_le_mul (area_small v w v₀ w₀) u₀.2.2 (abs_nonneg _) (by positivity)
    have k := mul_le_mul (area_small w u w₀ u₀) v₀.2.2 (abs_nonneg _) (by positivity)
    linarith
  exact (not_lt_of_ge (low.trans bnd)) bd

def onLine (a b c d i G : ℤ) := u.x = G*(a+c*i) ∧ u.y = G*(b+d*i)

theorem affine_eq {a b c d i j k G H M : ℤ}
    (u₀ : Small u R K) (v₀ : Small v R K) (w₀ : Small w R K)
    (bd : 6*R^2*K < B^2) (indep : a*d-b*c ≠ 0)
    (pi : onLine u a b c d i G) (pj : onLine v a b c d j H)
    (pk : onLine w a b c d k M) :
    (j-i)*G*H*w.z = M*((j*H*u.z-i*G*v.z) + k*(G*v.z-H*u.z)) := by
  have h := vanish u v w u₀ v₀ w₀ bd
  unfold det area at h
  rw [pi.1,pi.2,pj.1,pj.2,pk.1,pk.2] at h
  apply mul_left_cancel₀ indep
  linear_combination h

#print axioms det_dvd
#print axioms vanish
#print axioms affine_eq

end Lift
end ThreeCubesResearch.ICN.Center
