import Dec31FRRadical

/-! Finite reconstruction of an integral point from congruent squared coordinates. -/
namespace ThreeCubesResearch.FR

open Stride XS
set_option maxHeartbeats 900000

variable {M m : ℕ} {n D u v u₀ u₁ u₂ v₀ v₁ v₂ : ℤ} {Z A : Vec} {i : Fin 3}

theorem Sample.linear (s : Sample m n D A Z) :
    (m:ℤ) ∣ A 0*Z 0 + A 1*Z 1 + A 2*Z 2 - n*D := by
  have h := dvd_add (dvd_add (dvd_mul_of_dvd_left (s.squares 0) (Z 0))
    (dvd_mul_of_dvd_left (s.squares 1) (Z 1))) (dvd_mul_of_dvd_left (s.squares 2) (Z 2))
  convert dvd_add h (dvd_mul_of_dvd_right s.level D) using 1 <;> try rfl
  unfold cube
  ring

theorem Data.linear (d : Data M n D A)
    (r : Ratio M n D A 0 u₀ v₀) (s : Ratio M n D A 1 u₁ v₁) (t : Ratio M n D A 2 u₂ v₂) :
    A 0*u₀*v₁*v₂ + A 1*v₀*u₁*v₂ + A 2*v₀*v₁*u₂ = n*D*v₀*v₁*v₂ := by
  have h : 2 ≤ cap M := by have := d.frame.cap_big; omega
  have x := (((d.ac 0).mul r.uc).mul s.vc).mul t.vc
  have y := (((d.ac 1).mul r.vc).mul s.uc).mul t.vc
  have z := (((d.ac 2).mul r.vc).mul s.vc).mul t.uc
  have w := (((d.nc.mul d.dc).mul r.vc).mul s.vc).mul t.vc
  apply sub_eq_zero.mp
  apply d.frame.cap_force _ (((x.plus y h).plus z h).minus w h) (by decide)
  intro p hp lp
  obtain ⟨Z,e⟩ := d.localPoint p hp lp
  have a := dvd_mul_of_dvd_left (r.atPoint _ _ e) (v₁*v₂)
  have b := dvd_mul_of_dvd_left (s.atPoint _ _ e) (v₀*v₂)
  have c := dvd_mul_of_dvd_left (t.atPoint _ _ e) (v₀*v₁)
  convert dvd_add (dvd_add (dvd_add a b) c) (dvd_mul_of_dvd_left e.linear (v₀*v₁*v₂)) using 1 <;> try rfl
  ring

theorem Ratio.less (r : Ratio M n D A i u v) (h : |A i| ≤ |D|) (hd : D ≠ 0) :
    |u| ≤ |v| := by
  have x := congrArg abs r.square
  rw [abs_mul,abs_mul,abs_pow,abs_pow] at x
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (abs_nonneg _) (by decide : 2 ≠ (0:ℕ))).mp
  exact le_of_mul_le_mul_left (x.le.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)))
    (abs_pos.mpr hd)

theorem Data.den_bound (d : Data M n D A) (hn : n ≠ 0)
    (r : Ratio M n D A 0 u₀ v₀) (s : Ratio M n D A 1 u₁ v₁) (t : Ratio M n D A 2 u₂ v₂) :
    |D| ≤ (M:ℤ)^2 := by
  by_contra! b
  have bound : ∀ i, |A i| ≤ |D| := by
    intro i
    have := d.small i
    linarith [abs_nonneg (A i)]
  have a := r.less (bound 0) d.den
  have c := s.less (bound 1) d.den
  have f := t.less (bound 2) d.den
  have norm : |n*D*v₀*v₁*v₂| ≤ (|A 0|+|A 1|+|A 2|)*|v₀| * |v₁| * |v₂| := by
    rw [← d.linear r s t, add_mul,add_mul,add_mul, add_mul,add_mul,add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      simp only [abs_mul]
      gcongr
    simp only [abs_mul]
    gcongr
  have h : |A 0|+|A 1|+|A 2| < |n| * |D| := by
    have g : 1 ≤ |n| := by have := abs_pos.mpr hn; omega
    linarith only [d.small 0,d.small 1,d.small 2,b,
      mul_le_mul_of_nonneg_right g (abs_nonneg D)]
  simp only [abs_mul] at norm
  exact norm.not_gt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right h (abs_pos.mpr r.vn)) (abs_pos.mpr s.vn)) (abs_pos.mpr t.vn))

theorem Ratio.integral (r : Ratio M n D A i u v) (d : Data M n D A)
    (b : |D| ≤ (M:ℤ)^2) : ∃ x : ℤ, u=v*x ∧ D*x^2=A i := by
  obtain ⟨x,l⟩ := whole d.den b
    (fun p hp lp => by
      obtain ⟨Z,e⟩ := d.localPoint p hp lp
      exact ⟨Z i,e.squares i⟩) r.square r.vn
  refine ⟨x,l,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 r.vn)
  have g := r.square
  rw [l] at g
  linear_combination g

theorem Data.recover (d : Data M n D A) : Represented n := by
  by_contra hn
  obtain ⟨u₀,v₀,r⟩ := d.ratio hn 0
  obtain ⟨u₁,v₁,s⟩ := d.ratio hn 1
  obtain ⟨u₂,v₂,t⟩ := d.ratio hn 2
  have b := d.den_bound (MeshSharp.nz_of_absent hn) r s t
  obtain ⟨x,i,h⟩ := r.integral d b
  obtain ⟨y,j,g⟩ := s.integral d b
  obtain ⟨z,k,f⟩ := t.integral d b
  have w := d.linear r s t
  rw [i,j,k,←h,←g,←f] at w
  apply hn
  refine ⟨x,y,z,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero d.den r.vn) s.vn) t.vn)
  linear_combination w

#print axioms Data.den_bound
#print axioms Data.recover

end ThreeCubesResearch.FR
