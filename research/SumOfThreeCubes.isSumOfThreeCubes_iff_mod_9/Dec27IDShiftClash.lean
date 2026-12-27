import Dec27IDShiftScaled

/-! Eliminate a normalized second direction by reduction at three. -/
namespace ThreeCubesResearch.IDShift.Pt
open NormGrid

variable {m u v w a b c : ℤ} {P Q R : Pt}

private theorem test : ∀ u v w a b c : ZMod 3, u^3+v^3+w^3≠0 →
    u^2+v^2+w^2=0 → a^3+b^3+c^3=0 → u*a^2+v*b^2+w*c^2=0 →
    u*a+v*b+w*c=0 → a=0 ∧ b=0 ∧ c=0 := by decide

private theorem reduced (h1 : ¬3∣u^3+v^3+w^3) (h2 : 3∣u^2+v^2+w^2)
    (h3 : 3∣a^3+b^3+c^3) (h4 : 3∣u*a^2+v*b^2+w*c^2) (h5 : 3∣u*a+v*b+w*c) :
    3∣a ∧ 3∣b ∧ 3∣c := by
  have k1 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (u^3+v^3+w^3) 3).mp h1
  have k2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h2
  have k3 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h3
  have k4 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h4
  have k5 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h5
  push_cast at k1 k2 k3 k4 k5
  obtain ⟨ha,hb,hc⟩ := test _ _ _ _ _ _ k1 k2 k3 k4 k5
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc⟩

theorem clash (hm : ¬3∣m) (hp : Profile P.x P.y P.z)
    (hq : cube (3*m) Q=0) (hr : 3∣Q.r) (ht : pol (3*m) Q P=0)
    (hpr : primitive Q) (hk : cube (3*m) R=0) (ha : 3∣R.r)
    (hb : R.t=0) (hp' : pol (3*m) R Q=0)
    (he : mixed (3*m) P Q R=0) (hpr' : primitive R) : False := by
  obtain ⟨-,r,s,u,v,w,hr,hs,hx,hy,hz,h1,h2⟩ := scaled hm hp hq hr ht hpr
  have h3 : 3∣R.x^3+R.y^3+R.z^3 :=
    ⟨m*R.norm (3*m),by unfold cube at hk;linear_combination hk⟩
  obtain ⟨d,hd⟩ := ha
  have h4 : 3∣u*R.x^2+v*R.y^2+w*R.z^2 := by
    refine ⟨m*(9*r*d^2+3*m*(s*R.s^2-Q.t*d*R.s)),?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    simp only [pol,hx,hy,hz,hr,hs,hd,hb] at hp'
    linear_combination hp'
  have h5 : 3∣u*R.x+v*R.y+w*R.z := by
    obtain ⟨i,hi⟩ := hp.xy
    obtain ⟨j,hj⟩ := hp.xz
    apply (Int.prime_three.coprime_iff_not_dvd.mpr hp.unit).dvd_of_dvd_mul_left
    apply (Int.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬(3:ℤ)∣2)).dvd_of_dvd_mul_left
    refine ⟨m*(P.r*(2*r*R.r-m*(Q.s*R.t+Q.t*R.s))+
        m*(P.s*(2*Q.s*R.s-3*r*R.t-Q.t*R.r)+P.t*(6*m*Q.t*R.t-3*r*R.s-Q.s*R.r)))+
        2*(i*v*R.y+j*w*R.z),?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    simp only [mixed,hx,hy,hz,hr] at he
    linear_combination he+6*v*R.y*hi+6*w*R.z*hj
  obtain ⟨h6,h7,h8⟩ := reduced h1 h2 h3 h4 h5
  have h9 : 3∣R.r := ⟨d,hd⟩
  exact hpr' ⟨h9,secondary hm hk h9 h6 h7 h8,by rw [hb];exact dvd_zero _,h6,h7,h8⟩

#print axioms clash
end ThreeCubesResearch.IDShift.Pt
