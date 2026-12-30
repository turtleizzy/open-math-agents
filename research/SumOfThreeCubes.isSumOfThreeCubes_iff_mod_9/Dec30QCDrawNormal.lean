import Dec30QCDrawTilt

/-! Separation of the entire modular normal line in the original coordinates. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

variable {q : ℕ} {c m a b D : ℤ} {u v : Vec}

def Normal (q : ℕ) (u v : Vec) :=
  ∀ i j, v i*u j^2 ≡ v j*u i^2 [ZMOD (q:ℤ)]

theorem Normal.pair (h : Normal q u v) (e : (q:ℤ) ∣ cube u-m) (i) :
    m * v i ≡ dot u v*u i^2 [ZMOD (q:ℤ)] := by
  have t (j) := (h i j).mul_left (u j)
  apply ((Int.modEq_iff_dvd.mpr e).mul_right (v i)).trans
  rw [show cube u * v i = u 0*(v i*u 0^2)+u 1*(v i*u 1^2)+u 2*(v i*u 2^2) by
    unfold cube;ring,show dot u v * u i^2 =
    u 0*(v 0*u i^2)+u 1*(v 1*u i^2)+u 2*(v 2*u i^2) by unfold dot;ring]
  exact ((t 0).add (t 1)).add (t 2)

theorem Aligned.from_normal (e : Aligned q c a b u)
    (s : (q:ℤ) ∣ cube u - m) (d : Normal q u v) :
    line q a b (m • front c v) := by
  have go {i t} (fi : front c v i = c^2*v i)
      (a : c^2*u i^2 ≡ t*u 2^2 [ZMOD (q:ℤ)]) :
      (q:ℤ) ∣ (m • front c v) i - t*(m • front c v) 2 := by
    simp only [Pi.smul_apply,smul_eq_mul,fi]
    have f := (d.pair s i).mul_left (c^2)
    have g := (d.pair s 2).mul_left t
    have z : c^2*(m*v i) ≡ t*(m*v 2) [ZMOD (q:ℤ)] := by
      apply f.trans
      apply Int.ModEq.trans _ g.symm
      rw [mul_left_comm (c^2), mul_left_comm t]
      exact a.mul_left _
    rw [mul_left_comm]
    exact z.symm.dvd
  rw [line_iff]
  exact ⟨go rfl e.1,go rfl e.2⟩

theorem Aligned.normal_lower (z : c ≠ 0) (h : m ≠ 0) (wide : Wide q a b D)
    (e : Aligned q c a b u) (s : (q:ℤ) ∣ cube u - m) (nv : v ≠ 0) (d : Normal q u v) :
    D ≤ |m| * c^2 * sz v := by
  have nz := smul_ne_zero h (scale_nz z nv).1
  have b := wide _ (e.from_normal s d) nz
  rw [sc_sz] at b
  rw [mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (scale_sz z v).1 (abs_nonneg _))

#print axioms Aligned.normal_lower

end Draw

end ThreeCubesResearch.QC
