import Dec30QCDrawSeed
import Dec30QCDrawFrame
import Dec30QCKitUpper

/-! Transport of the tangent frame with a fixed coordinate multiplier. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

variable {q : ℕ} {c m a b D H : ℤ} {u v : Vec}

def front (c : ℤ) (v : Vec) : Vec := ![c^2*v 0,c^2*v 1,v 2]
def back (c : ℤ) (v : Vec) : Vec := ![v 0,v 1,c^2*v 2]

theorem scale_lower (z : c ≠ 0) : 1 ≤ c^2 := by
  have h : 0 < c^2 := sq_pos_of_ne_zero z
  omega

theorem scale_sz (z : c ≠ 0) (v : Vec) :
    sz (front c v) ≤ c^2 * sz v ∧ sz (back c v) ≤ c^2 * sz v := by
  have t (i) : |v i| ≤ c^2 * sz v :=
    (coord v i).trans (le_mul_of_one_le_left (sz_nonneg v) (scale_lower z))
  have s (i) : |c^2 * v i| ≤ c^2 * sz v := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left (coord v i) (sq_nonneg c)
  constructor <;> apply bound <;> intro i <;> fin_cases i <;> simp [front,back] <;>
    first | exact t _ | exact s _ | simpa using s 0 | simpa using s 1 | simpa using s 2

theorem scale_nz (z : c ≠ 0) (h : v ≠ 0) : front c v ≠ 0 ∧ back c v ≠ 0 := by
  constructor <;> intro e <;> apply h <;> ext i <;> have t := congrFun e i <;>
    fin_cases i <;> simp [front,back,z] at t ⊢ <;> exact t

theorem Aligned.pair (e : Aligned q c a b u) (v : Vec) :
    (q:ℤ) ∣ polar (front c v) u - u 2^2*dot v (dir a b) := by
  rw [show polar (front c v) u - u 2^2*dot v (dir a b) =
    (c^2*u 0^2-a*u 2^2)*v 0+(c^2*u 1^2-b*u 2^2)*v 1 by
    simp [front,polar,dot,dir];ring]
  exact dvd_add (dvd_mul_of_dvd_left e.1.symm.dvd _) (dvd_mul_of_dvd_left e.2.symm.dvd _)

theorem Aligned.apply_frame (z : c ≠ 0) (e : Aligned q c a b u) (f : frame (ortho q a b) H) :
    frame (fun w => (q:ℤ) ∣ polar w u) (c^2*H) := by
  have go {w} (h : ortho q a b w) : (q:ℤ) ∣ polar (front c w) u :=
    (dvd_sub_left (dvd_mul_of_dvd_right h _)).mp (e.pair w)
  have size {w} (h : sz w ≤ H) : sz (front c w) ≤ c^2*H :=
    (scale_sz z w).1.trans (mul_le_mul_of_nonneg_left h (sq_nonneg c))
  obtain ⟨x,y,w,hx,hy,hw,sx,sy,sw,n⟩ := f
  refine ⟨front c x,front c y,front c w,go hx,go hy,go hw,size sx,size sy,size sw,?_⟩
  rw [show det (front c x) (front c y) (front c w) = c^4*det x y w by
    simp [det,dot,cross,front];ring]
  exact mul_ne_zero (pow_ne_zero _ z) n

theorem Aligned.short (z : c ≠ 0) (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (wide : Wide q a b D) (e : Aligned q c a b u) (hit : (q:ℤ)^2 ∣ cube u-m) :
    ∃ T : Vec, (∀ i, T i ≡ u i [ZMOD (q:ℤ)]) ∧ (q:ℤ)^2 ∣ cube T-m ∧ sz T ≤ 3*q*(c^2*H) := by
  obtain ⟨w,tw,sw⟩ := Kit.cut hq
    (e.apply_frame z (tangent_frame hq h d small enough wide))
  refine ⟨u-(q:ℤ) • w,?_,?_,sw⟩
  · intro i
    rw [Int.modEq_iff_dvd]
    simp
  rw [sub_eq_add_neg u,←smul_neg]
  apply (hit_move hq hit _).mpr
  rw [show polar (-w) u= -(polar w u) by simp [polar];ring]
  exact dvd_mul_of_dvd_right (dvd_neg.mpr tw) _

#print axioms Aligned.short
#print axioms scale_nz

end Draw

end ThreeCubesResearch.QC
