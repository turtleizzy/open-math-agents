import Dec28CompressHard

/-! A lower bound on the complementary factor from the size of the input product. -/
namespace ThreeCubesResearch.Compress

variable {a b j t : ℤ}

theorem abs_three (ht : t≠0) (dv : 3∣t) : 3 ≤ |t| :=
  Int.le_of_dvd (abs_pos.mpr ht) ((dvd_abs ..).mpr dv)

theorem factor_nonunit (ht : 3≤|t|) : ¬IsUnit (factor t) := by
  have p : 1<factor t := by
    unfold factor
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at ht
      nlinarith
    rw [abs_of_nonpos h] at ht
    nlinarith
  intro hu
  have h := Int.le_of_dvd (by decide : (0:ℤ)<1) hu.dvd
  omega

theorem size (h : 3≤|v a b j|) : 324 < |cofactor a b j| := by
  have nt : v a b j≠0 := abs_pos.mp (by omega)
  have ha : a≠0 := fun e => nt (by simp [v,e])
  have hb : |b|≤|v a b j| := Int.le_of_dvd (abs_pos.mpr nt)
    ((abs_dvd_abs ..).mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
  have mc : 27 ≤ |v a b j|^3 := by
    simpa using pow_le_pow_left₀ (by decide : (0:ℤ)≤3) h 3
  have p : |v a b j|^3 ≤ |L a b j| + 1 := by
    rw [←abs_pow]
    simpa [L] using abs_sub (L a b j) 1
  have q : |L a b j| ≤ |L a b j+1|+1 := by
    simpa using abs_sub (L a b j+1) 1
  have f : 1≤|a|^3 := one_le_pow₀ (abs_pos.mpr ha)
  have g : |L a b j| ≤ |L a b j|^2 := le_self_pow₀ (by omega) (by decide)
  have u : 1000≤|L a b j+1|^3 := by
    have e : (10:ℤ)≤|L a b j+1| := by omega
    simpa using pow_le_pow_left₀ (by decide : (0:ℤ)≤10) e 3
  have r : 1*|L a b j| * 1000 ≤ |a^3*L a b j^2*(L a b j+1)^3| := by
    simp only [abs_mul,abs_pow]
    exact mul_le_mul (mul_le_mul f g (by positivity) (by positivity))
      u (by positivity) (by positivity)
  have d := abs_sub (108*b^3) (cofactor a b j)
  rw [show 108*b^3-cofactor a b j=a^3*L a b j^2*(L a b j+1)^3 by unfold cofactor;ring,
    abs_mul (108:ℤ),abs_pow b] at d
  norm_num at d r
  have e := pow_le_pow_left₀ (abs_nonneg b) hb 3
  linarith only [d,e,r,mc,p]

#print axioms size

end ThreeCubesResearch.Compress
