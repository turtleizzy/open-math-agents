import Dec27GEOrbitGap

/-! A quantitative restriction on how a global square could split the local roots. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {a n p u v x y P U k q : ℤ}

private theorem scales (ha : 4≤a) (hv : a≤v) (hp : v^2≤P)
    (hu : a^3*P^3≤U*v) : a^4*P≤U := by
  have vp : v≤P := by nlinarith
  have pa : 0<a := by omega
  have pp : 0<P := by omega
  have ap : a*v≤P^2 := by rw [sq]; exact mul_le_mul (le_trans hv vp) vp (by omega) (by omega)
  apply le_of_mul_le_mul_right _ (show 0<v by omega)
  have t := mul_le_mul_of_nonneg_left ap (show 0≤a^3*P by positivity)
  linarith only [t,hu]

private theorem left_sq (ha : 4≤a) (hv : a≤v) (hp : v^2≤P)
    (hu : a^4*P≤U) (hxy : (x+y)^2=P^2)
    (h : 3*P*x*y= -U*(U^2-3*a*U*P+3*a^2*P^2-v)) :
    P*x^2≤U^3 := by
  have vp : v≤P := by nlinarith
  have pa : 0<a := by omega
  have pp : 0<P := by omega
  have ap : 4*P≤a*P := mul_le_mul_of_nonneg_right ha (by omega)
  have au : a*P≤U := by
    have h4 : a≤a^4 := by
      have t := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) ha 3
      nlinarith only [ha,t,mul_nonneg (show 0≤a by omega) (show 0≤a^3-1 by omega)]
    exact le_trans (mul_le_mul_of_nonneg_right h4 (by omega)) hu
  have h1 := mul_nonneg (show 0≤3*a*P by positivity) (sub_nonneg.mpr au)
  have h2 := mul_nonneg (show 0≤U by omega)
      (show 0≤3*a*U*P-3*a^2*P^2+v by linarith only [h1,hv,ha])
  have h3 := pow_le_pow_left₀ (show 0≤4*P by omega)
    (ap.trans au) 3
  have h4 := mul_nonneg (show 0≤P by omega)
    (show 0≤2*P^2-2*x*y-x^2 by nlinarith only [hxy,sq_nonneg (x+y),sq_nonneg y])
  linarith only [h,h2,h3,h4,show 0≤P^3 by positivity]

private theorem small (ha : 4≤a) (hv : a≤v) (hp : v^2≤ |p|)
    (hu : a^3*|p|^3≤ |u| *v) (hx : |p| *x^2≤ |u|^3) :
    (u*(v-3*a^2*p^2)+3*p^2*x)^2<v*(u^2)^2 := by
  have vp : v≤ |p| := by nlinarith
  have pa : 0<a := by omega
  have pp : 0< |p| := by omega
  have au := scales ha hv hp hu
  have hu' : 0< |u| := by
    have h : 0<a^4*|p| := by positivity
    omega
  have vp2 : v≤p^2 := by nlinarith [sq_abs p]
  have t := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) ha 2
  have v2 : v≤3*a^2*p^2 := by
    nlinarith only [t,vp2,ha,hv,mul_nonneg (sub_nonneg.mpr t) (sq_nonneg p)]
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr v2)
      (show 3*a^2*p^2-v ≤ 3*a^2*p^2 by omega) 2
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  have h3 := mul_le_mul_of_nonneg_right au (show 0≤9*|p|^3*u^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hx (show 0≤9*|p|^3 by positivity)
  have h5 : 36*|p|^3< |u| *v := by
    apply lt_of_lt_of_le _ hu
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) ha 3
    omega
  have h6 := mul_lt_mul_of_pos_right h5 (show 0< |u|^3 by positivity)
  have h7 : |p|^4=p^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul]
  have h8 : |u|^4=u^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul]
  have h9 : |u|^3= |u| *u^2 := by rw [pow_succ',sq_abs]
  rw [show 9*|p|^3*(|p| *x^2)=9*|p|^4*x^2 by ring,h7,h9] at h4
  rw [show a^4*|p| *(9*|p|^3*u^2)=9*a^4*|p|^4*u^2 by ring,h7] at h3
  rw [show |u| *v*|u|^3= |u|^4*v by ring,h8,h9] at h6
  linarith only [h2,h3,h4,h6,sq_nonneg (u*(v-3*a^2*p^2)-3*p^2*x)]

theorem branch (ha : 4≤a) (hv : a≤v) (hp : v^2≤ |p|)
    (hn : |n|< |p|^3) (sg : u*p<0)
    (h : n=u*v+(a^3+1)*p^3) (hd : 3*p ∣ u^2-v)
    (xy : x+y=p) (lev : (u+a*p)^3+x^3+y^3=n)
    (hq : q≠0) (hk : x*q=u*k) :
    3*|p|≤v*q^4 := by
  have hu : a^3*|p|^3≤ |u| *v := by
    have t := abs_sub_abs_le_abs_sub ((a^3+1)*p^3) n
    have ap : 0<a := by omega
    rw [show (a^3+1)*p^3-n= -(u*v) by linear_combination -h,
      abs_neg,abs_mul,abs_mul,abs_pow,abs_of_pos (show 0<a^3+1 by positivity),
      abs_of_pos (show 0<v by omega)] at t
    linarith only [t,hn]
  have hxy : 3*p*x*y=u*(u^2+3*a*u*p+3*a^2*p^2-v) := by
    linear_combination -lev-h + (x^2-x*y+y^2+p*(x+y)+p^2)*xy
  have absxy : 3*|p| *x*y= -|u| *(|u|^2-3*a*|u| *|p|+3*a^2*|p|^2-v) := by
    rcases mul_neg_iff.mp sg with ⟨hu,hp⟩|⟨hu,hp⟩
    · rw [abs_of_neg hp,abs_of_pos hu]
      linear_combination -hxy
    · rw [abs_of_pos hp,abs_of_neg hu]
      linear_combination hxy
  have hx := left_sq ha hv hp (scales ha hv hp hu) (by rw [xy,sq_abs]) absxy
  have sl := small ha hv hp hu hx
  let r := q^2*u+3*p*(k^2+a*q^2)
  have er : u^2*r=q^2*(u*(v-3*a^2*p^2)+3*p^2*x) := by
    unfold r
    linear_combination -q^2*hxy+3*p*q^2*x*xy-3*p*(u*k+x*q)*hk
  have lt : r^2<v*q^4 := by
    have neg : u≠0 := by rintro rfl; simp at sg
    apply lt_of_mul_lt_mul_left _ (show 0≤(u^2)^2 by positivity)
    rw [←mul_pow,er,mul_pow]
    have d := mul_lt_mul_of_pos_left sl (show 0<(q^2)^2 by positivity)
    linarith only [d]
  have dvd : 3*p∣v*q^4-r^2 := by
    obtain ⟨z,hz⟩ := hd
    refine ⟨-z*q^4-(k^2+a*q^2)*(2*q^2*u+3*p*(k^2+a*q^2)),?_⟩
    unfold r
    linear_combination -q^4*hz
  have le := Int.le_of_dvd (sub_pos.mpr lt) ((abs_dvd _ _).mpr dvd)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at le
  linarith only [le,sq_nonneg r]

#print axioms branch

end ThreeCubesResearch.GURec.State.Shift.Orbit
