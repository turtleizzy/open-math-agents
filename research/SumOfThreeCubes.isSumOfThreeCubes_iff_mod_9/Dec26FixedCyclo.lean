import Dec26FixedSeed

/-! If a primitive 27th root of unity is fixed, an elementary
factorization produces a generator for the ramification above three.
No uniqueness of the prime over three is required. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R]

theorem red_cube_one {x : R} (h : red 3 (x^3)=1) : red 3 x=1 := by
  let : IsReduced (ModRed (3:R)) := reduced _
  apply sub_eq_zero.mp
  apply isNilpotent_iff_eq_zero.mp
  refine ⟨3,?_⟩
  rw [map_pow] at h
  linear_combination h + (red 3 x - (red 3 x)^2)*(r3 (R:=R))

theorem cube_of_third {w : R} (hw : w^2+w+1=0) : w^3=1 := by
  linear_combination (w-1)*hw

private theorem divides {y w : R} (hw : w^2+w+1=0) {m : ℕ} (hm : y^m=w) :
    (1-y)^3 ∣ 1-y^3 := by
  have hd (j : ℕ) : 1-y ∣ 1-w^j*y := by
    rw [←hm,←pow_mul,←pow_succ]
    exact one_sub_dvd_one_sub_pow _ _
  have he : 1-y^3 = (1-y)*(1-w^1*y)*(1-w^2*y) := by
    linear_combination (y-y^2)*hw + (y^3-y^2)*(cube_of_third hw)
  rw [he,show (1-y)^3=(1-y)*(1-y)*(1-y) by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (hd 1)) (hd 2)

variable [IsDomain R] [CharZero R]

private theorem step {y w H : R} (hw : w^2+w+1=0) {m : ℕ} (hm : y^m=w)
    (h3 : 3=(1-y^3)*H) (hH : red 3 H=0) :
    ∃ U : R, IsUnit U ∧ red 3 U=1 ∧ (1-y)^3=(1-y^3)*U := by
  let U := 1-H*y*(1-y)
  have he : (1-y)^3=(1-y^3)*U := by
    unfold U
    linear_combination -y*(1-y)*h3
  refine ⟨U,?_,by simp [U,hH],he⟩
  obtain ⟨b,hb⟩ := divides hw hm
  have hn : 1-y^3 ≠ 0 := by
    intro e
    rw [e,zero_mul] at h3
    norm_num at h3
  apply IsUnit.of_mul_eq_one b
  apply mul_left_cancel₀ hn
  rw [←mul_assoc,←he,←hb,mul_one]

theorem generator {w v z : R} (hw : w^2+w+1=0) (hv : v^3=w) (hz : z^3=v) :
    ∃ W : R, IsUnit W ∧ (red 3 W)^2=1 ∧ (1-z)^18=3*W := by
  have hw3 := cube_of_third hw
  have hu : IsUnit w := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (hw3.symm ▸ isUnit_one)
  have hr : red 3 w=1 := red_cube_one (by rw [hw3,map_one])
  let H := -w^2*(1-w)
  have hl : (1-w)^2= -3*w := by linear_combination hw
  have h3 : 3=(1-v^3)*H := by
    rw [hv]
    unfold H
    linear_combination w^2*hl - 3*hw3
  have hH : red 3 H=0 := by simp [H,hr]
  obtain ⟨U,hu',hr',he⟩ := step hw hv h3 hH
  rw [hv] at he h3
  have h3' : 3=(1-z^3)*((1+v+v^2)*H) := by
    rw [hz]
    linear_combination h3 + H*hv
  have hz9 : z^9=w := by rw [show 9=3*3 by decide,pow_mul,hz,hv]
  obtain ⟨V,hV,hrV,heV⟩ := step hw hz9 h3' (by simp [hH])
  rw [hz] at heV
  refine ⟨-w*U^2*V^6,(hu.neg.mul (hu'.pow _)).mul (hV.pow _),?_,?_⟩
  · simp [hr,hr',hrV]
  · rw [show 18=3*6 by decide,pow_mul,heV,mul_pow,show 6=3*2 by decide,
        pow_mul (1-v),he,mul_pow,hl]
    ring

end ThreeCubesResearch.Fixed
