import Dec29FXMeshLevel

/-! Arithmetic comparison of two moduli in the metric lower bound. -/
namespace ThreeCubesResearch.FX.AllMetric

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

variable {q l : ℕ} {n c : ℤ} {x y v u : Vec}

theorem dot_size (u v : Vec) : |dot u v| ≤ 3*sz u*sz v := by
  unfold dot
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_add_le _ _) (pair u v 2 2)
    _ ≤ _ := add_le_add (add_le_add (pair u v 0 0) (pair u v 1 1)) le_rfl
    _ = _ := by ring

theorem scalar_modulus (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q v (c • Grad x)) :
    (q:ℤ)^2 ∣ dot v y-dot v x := by
  unfold Mesh.congr at hxy
  choose w hw using hxy
  have eq : y=x+(q:ℤ) • w := sub_eq_iff_eq_add'.mp (funext hw)
  rw [eq] at hy ⊢
  have ht := h3.dvd_of_dvd_mul_left ((hit_move hq hx w).mp hy)
  have hv' := dvd_add (hv.pairing w) (dvd_mul_of_dvd_right ht c)
  have h : (q:ℤ) ∣ dot w v := by
    rw [show dot w v - dot w (c • Grad x) + c * polar w x = dot w v by
      simp [Grad,dot,polar]
      ring] at hv'
    exact hv'
  rw [show dot v (x + (q:ℤ) • w)-dot v x = (q:ℤ)*dot w v by simp [dot]; ring]
  exact (pow_two (q:ℤ)) ▸ mul_dvd_mul (dvd_refl _) h

theorem scalar_test (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q v (c • Grad x))
    (hsmall : 3*sz v*(sz y+sz x) < (q:ℤ)^2) (hu : Mesh.congr l u y) :
    (l:ℤ) ∣ dot v u-dot v x := by
  have h := scalar_modulus hq h3 hx hy hxy hv
  have he : dot v y = dot v x := by
    have hs : |dot v y-dot v x| < (q:ℤ)^2 := by
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add (dot_size v y) (dot_size v x)
        _ = _ := (mul_add _ _ _).symm
        _ < _ := hsmall
    by_contra e
    have pos := abs_pos.mpr (sub_ne_zero.mpr e)
    exact hs.not_ge (Int.le_of_dvd pos ((dvd_abs ..).mpr h))
  rw [←he]
  exact hu.pairing v

#print axioms scalar_modulus
#print axioms scalar_test

end ThreeCubesResearch.FX.AllMetric
