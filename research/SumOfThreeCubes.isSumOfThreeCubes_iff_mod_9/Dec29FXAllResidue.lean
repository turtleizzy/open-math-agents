import Dec29FXAllMoment

/-! The auxiliary modulus can be used even when the original
modulus has no known short representative. -/
namespace ThreeCubesResearch.FX.AllMetric

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

variable {q l : ℕ} {n c b : ℤ} {x y v u : Vec}

theorem residue_test (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q v (c • Grad x))
    (hb : (q:ℤ)^2 ∣ dot v x - b) (hb' : 2 * |b| ≤ (q:ℤ)^2)
    (hsmall : 6*sz v*sz y < (q:ℤ)^2) (hu : Mesh.congr l u y) :
    (l:ℤ) ∣ dot v u-b := by
  have hd := dvd_add (scalar_modulus hq h3 hx hy hxy hv) hb
  rw [sub_add_sub_cancel] at hd
  have he : dot v y = b := by
    have hlo : 2 * |dot v y| < (q:ℤ)^2 := by linarith only [dot_size v y,hsmall]
    have hs : |dot v y-b| < (q:ℤ)^2 := by
      linarith only [abs_sub (dot v y) b,hb',hlo]
    by_contra h
    exact hs.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h))
      ((dvd_abs ..).mpr hd))
  rw [←he]
  exact hu.pairing v

theorem plane_cubic {k : Type*} [Field k] (h : (3:k) ≠ 0) (a b : k) :
    1+a^3 ≠ 0 ∨ 1+b^3 ≠ 0 ∨ 3*a^2*b ≠ 0 := by
  by_cases ha : a = 0
  · left
    simp [ha]
  by_cases hb : b = 0
  · right
    left
    simp [hb]
  exact Or.inr (Or.inr (mul_ne_zero (mul_ne_zero h (pow_ne_zero _ ha)) hb))

#print axioms residue_test
#print axioms plane_cubic

end ThreeCubesResearch.FX.AllMetric
