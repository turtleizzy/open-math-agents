import Dec29FXAllScalar

/-! Scalar comparison with the factor of three and any fixed gradient content left in.
    The mixed-modulus conclusion is valid even when the prime divides the multiplier. -/

namespace ThreeCubesResearch.FX.Plane
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh ThreeCubesResearch.FX.AllMetric

variable {q m : ℕ} {n k D : ℤ} {x y z v : Vec}

theorem move (hq : 0 < q)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q (D • v) (k • Grad x)) :
    (q:ℤ)^2 ∣ 3*D*(dot v y-dot v x) := by
  unfold Mesh.congr at hxy
  choose w hw using hxy
  have eq : y=x+(q:ℤ) • w := sub_eq_iff_eq_add'.mp (funext hw)
  rw [eq] at hy ⊢
  have ht := (hit_move hq hx w).mp hy
  have he := dvd_add (dvd_mul_of_dvd_right (hv.pairing w) 3) (dvd_mul_of_dvd_right ht k)
  have h : (q:ℤ) ∣ 3*D*dot v w := by
    convert he using 1 <;> try rfl
    simp [Grad,dot,polar]
    ring
  rw [show 3*D*(dot v (x+(q:ℤ) • w)-dot v x)=(q:ℤ)*(3*D*dot v w)
    by simp [dot];ring, pow_two]
  exact mul_dvd_mul (dvd_refl _) h

theorem keep (hq : 0 < q) (hd : D ≠ 0)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q (D • v) (k • Grad x))
    (hs : |3*D| * (3*sz v*(sz y+sz x)) < (q:ℤ)^2) :
    dot v y=dot v x := by
  by_contra ne
  have h := move hq hx hy hxy hv
  have hle := Int.le_of_dvd (abs_pos.mpr
    (mul_ne_zero (mul_ne_zero (by decide : (3:ℤ) ≠ 0) hd) (sub_ne_zero.mpr ne)))
    ((dvd_abs ..).mpr h)
  apply hs.not_ge
  rw [abs_mul] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add (dot_size v y)
    (dot_size v x)).trans_eq (mul_add _ _ _).symm)

theorem mixed (hq : 0 < q) (hd : D ≠ 0)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q (D • v) (k • Grad x))
    (hs : |3*D| * (3*sz v*(sz y+sz x)) < (q:ℤ)^2)
    (hm : Mesh.congr m y z) : (m:ℤ) ∣ dot v x-dot v z := by
  rw [←keep hq hd hx hy hxy hv hs]
  exact hm.pairing v

theorem lift_gap {a b k x y u v : ℤ} (h : a*x+b*y=k)
    (j : a*u+b*v=k) (hab : IsCoprime a b) :
    ∃ t : ℤ, u-x= -b*t ∧ v-y=a*t := by
  obtain ⟨r,s,he⟩ := hab
  refine ⟨r*(v-y)-s*(u-x),?_,?_⟩
  · linear_combination r*(j-h)-(u-x)*he
  · linear_combination s*(j-h)-(v-y)*he

theorem multiple {a b k x y u v : ℤ} (h : a*x+b*y=k)
    (j : a*u+b*v=k) (hab : IsCoprime a b) :
    ∃ t : ℤ, u-x= -b*t ∧ v-y=a*t ∧
      ∀ m : ℤ, m ∣ u-x → m ∣ v-y → m ∣ t := by
  obtain ⟨t,hx,hy⟩ := lift_gap h j hab
  refine ⟨t,hx,hy,?_⟩
  intro m hu hv
  obtain ⟨r,s,e⟩ := hab
  rw [hx] at hu
  rw [hy] at hv
  convert dvd_sub (dvd_mul_of_dvd_right hv r) (dvd_mul_of_dvd_right hu s) using 1 <;> try rfl
  linear_combination -t*e

#print axioms move
#print axioms keep
#print axioms mixed
#print axioms lift_gap
#print axioms multiple
end ThreeCubesResearch.FX.Plane
