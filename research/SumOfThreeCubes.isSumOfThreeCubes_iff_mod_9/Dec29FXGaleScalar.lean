import Dec29FXAllScalar

/-! A low-degree interpolated scalar and an auxiliary modulus force a large representative. -/

namespace ThreeCubesResearch.FX.Gale
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh ThreeCubesResearch.FX.AllMetric

variable {q l : ℕ} {D W n k : ℤ} {u v x y : Vec}

theorem auxiliary (h : (q:ℤ)^2 ∣ D*dot v y-W)
    (hu : Mesh.congr l u y) (hb : ¬ (l:ℤ) ∣ D*dot v u-W) :
    (q:ℤ)^2 ≤ |D| * (3*sz v*sz y) + |W| := by
  have ne : D*dot v y-W ≠ 0 := by
    intro e
    apply hb
    rw [← sub_eq_zero.mp e, ← mul_sub]
    exact dvd_mul_of_dvd_right (hu.pairing v) _
  calc
    _ ≤ |D*dot v y-W| := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr h)
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (dot_size v y) (abs_nonneg D)) le_rfl

theorem scalar_lower (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q v (k • Grad x))
    (he : (q:ℤ)^2 ∣ D*dot v x-W) (hu : Mesh.congr l u y)
    (hb : ¬ (l:ℤ) ∣ D*dot v u-W) :
    (q:ℤ)^2 ≤ |D| * (3*sz v*sz y) + |W| := by
  apply auxiliary _ hu hb
  have e := scalar_modulus hq h3 hx hy hxy hv
  rw [show D*dot v y-W = D*(dot v y-dot v x)+(D*dot v x-W) by ring]
  exact dvd_add (dvd_mul_of_dvd_right e D) he

#print axioms auxiliary
#print axioms scalar_lower
end ThreeCubesResearch.FX.Gale
