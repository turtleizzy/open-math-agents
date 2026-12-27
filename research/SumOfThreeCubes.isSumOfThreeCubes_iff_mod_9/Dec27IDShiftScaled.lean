import Dec27IDShiftRadical

/-! A reduction at three for a possible ruling of a parabolic norm section. -/
namespace ThreeCubesResearch.IDShift.Pt
open NormGrid

variable {m u v w : ℤ} {P Q R : Pt}

private theorem zerotest : ∀ x y z : ZMod 9,
    x^3+y^3+z^3=0 → 3*(x^2+y^2+z^2)=0 → 3*x=0 ∧ 3*y=0 ∧ 3*z=0 := by decide

theorem drop (hc : 9∣u^3+v^3+w^3) (hs : 3∣u^2+v^2+w^2) : 3∣u ∧ 3∣v ∧ 3∣w := by
  have h1 : ((u:ZMod 9)^3+v^3+w^3)=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc
    push_cast at h
    exact h
  have h2 : 3*((u:ZMod 9)^2+v^2+w^2)=0 := by
    have hd : (9:ℤ)∣3*(u^2+v^2+w^2) := mul_dvd_mul (dvd_refl 3) hs
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
    push_cast at h
    exact h
  have div (a : ℤ) (h : 3*(a:ZMod 9)=0) : 3∣a := by
    have hh : (9:ℤ)∣3*a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast;exact h)
    omega
  obtain ⟨hu,hv,hw⟩ := zerotest _ _ _ h1 h2
  exact ⟨div _ hu,div _ hv,div _ hw⟩

theorem vanish (hq : cube (3*m) Q=0) (hr : 3∣Q.r)
    (hp : Profile P.x P.y P.z) (ht : pol (3*m) Q P=0) : 3∣Q.x ∧ 3∣Q.y ∧ 3∣Q.z := by
  apply drop
  · obtain ⟨r,hr⟩ := hr
    refine ⟨m*(9*r^3+m*Q.s^3+3*m^2*Q.t^3-9*m*r*Q.s*Q.t),?_⟩
    simp only [cube,norm,N,hr] at hq
    linear_combination hq
  obtain ⟨i,hi⟩ := hp.xy
  obtain ⟨j,hj⟩ := hp.xz
  apply (Int.prime_three.coprime_iff_not_dvd.mpr hp.unit).dvd_of_dvd_mul_left
  refine ⟨m*(P.r*(Q.r^2-3*m*Q.s*Q.t)+3*m*(P.s*(Q.s^2-Q.r*Q.t)+P.t*(3*m*Q.t^2-Q.r*Q.s)))+
    i*Q.y^2+j*Q.z^2,?_⟩
  unfold pol at ht
  linear_combination ht+Q.y^2*hi+Q.z^2*hj

theorem secondary (hm : ¬3∣m) (hq : cube (3*m) Q=0) (hr : 3∣Q.r)
    (hx : 3∣Q.x) (hy : 3∣Q.y) (hz : 3∣Q.z) : 3∣Q.s := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  apply ((Int.prime_three.coprime_iff_not_dvd.mpr hm).pow_right (n:=2)).dvd_of_dvd_mul_left
  refine ⟨x^3+y^3+z^3-m*(3*r^3+m^2*Q.t^3-3*m*r*Q.s*Q.t),?_⟩
  simp only [cube,norm,N,hr,hx,hy,hz] at hq
  apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
  linear_combination -hq

theorem scaled (hm : ¬3∣m) (hp : Profile P.x P.y P.z) (hq : cube (3*m) Q=0)
    (hr : 3∣Q.r) (ht : pol (3*m) Q P=0) (hpr : primitive Q) :
    ¬3∣Q.t ∧ ∃ r s u v w : ℤ, Q.r=3*r ∧ Q.s=3*s ∧ Q.x=3*u ∧ Q.y=3*v ∧ Q.z=3*w ∧
      ¬3∣u^3+v^3+w^3 ∧ 3∣u^2+v^2+w^2 := by
  obtain ⟨hx,hy,hz⟩ := vanish hq hr hp ht
  have hs := secondary hm hq hr hx hy hz
  have hn : ¬3∣Q.t := fun he => hpr ⟨hr,hs,he,hx,hy,hz⟩
  obtain ⟨r,hr⟩ := hr
  obtain ⟨s,hs⟩ := hs
  obtain ⟨u,hx⟩ := hx
  obtain ⟨v,hy⟩ := hy
  obtain ⟨w,hz⟩ := hz
  refine ⟨hn,r,s,u,v,w,hr,hs,hx,hy,hz,?_,?_⟩
  · rintro ⟨k,hk⟩
    apply hn
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    apply ((Int.prime_three.coprime_iff_not_dvd.mpr hm).pow_right (n:=3)).dvd_of_dvd_mul_left
    refine ⟨k-m*(r^3+3*m*s^3-3*m*r*s*Q.t),?_⟩
    apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
    simp only [cube,norm,N,hr,hs,hx,hy,hz] at hq
    linear_combination -hq+27*hk
  obtain ⟨i,hi⟩ := hp.xy
  obtain ⟨j,hj⟩ := hp.xz
  apply (Int.prime_three.coprime_iff_not_dvd.mpr hp.unit).dvd_of_dvd_mul_left
  refine ⟨m*(P.r*(r^2-m*s*Q.t)+m*(P.s*(3*s^2-r*Q.t)+P.t*(m*Q.t^2-3*r*s)))+
    i*v^2+j*w^2,?_⟩
  apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
  simp only [pol,hr,hs,hx,hy,hz] at ht
  linear_combination ht+9*v^2*hi+9*w^2*hj

#print axioms scaled
end ThreeCubesResearch.IDShift.Pt
