import Dec27IDShift

/-! The cubic and two polar coefficients of an auxiliary norm line at three. -/
namespace ThreeCubesResearch.IDShift
open NormGrid

structure Profile (x y z : ℤ) : Prop where
  unit : ¬3∣x
  xy : 3∣x-y
  xz : 3∣x-z

structure Flat (m r s t x y z b c u v w : ℤ) : Prop where
  cubic : u^3+v^3+w^3=9*m^2*(b^3+3*m*c^3)
  linear : x^2*u+y^2*v+z^2*w=9*m^2*(s^2*b+3*m*t^2*c-r*(s*c+t*b))
  quadratic : x*u^2+y*v^2+z*w^2=9*m^2*(s*b^2+3*m*t*c^2-r*b*c)

variable {m n r s t x y z b c u v w : ℤ}

theorem profile (hn : hard n) (hm : ¬3∣N n ⟨r,s,t⟩)
    (hp : valid n r s t x y z) : Profile x y z := by
  let a := n*N n ⟨r,s,t⟩
  have ha : hard a := by
    have : 3∣n := by unfold hard at hn;omega
    obtain ⟨k,hk⟩ := this
    have hk3 : ¬3∣k := by unfold hard at hn;omega
    have h3 := mt Int.prime_three.dvd_mul.mp (show ¬(3∣k ∨ 3∣N n ⟨r,s,t⟩) by tauto)
    unfold hard
    rw [show a=3*(k*N n ⟨r,s,t⟩) by dsimp [a];rw [←mul_assoc,←hk]]
    omega
  have hp' : valid a 1 0 0 x y z := by simp [valid,N];exact hp
  have he : N a ⟨1,0,0⟩%9=1 := by simp [N]
  exact ⟨(same ha he hp').1,
    (same ha he (show valid a 1 0 0 z x y by unfold valid at hp' ⊢;linear_combination hp')).2.2,
    (same ha he (show valid a 1 0 0 y x z by unfold valid at hp' ⊢;linear_combination hp')).2.2⟩

private theorem residue : ∀ u v w : ZMod 9,
    u^3+v^3+w^3=0 → 3*(u^2+v^2+w^2)=0 → 3*u=0 ∧ 3*v=0 ∧ 3*w=0 := by decide

theorem Flat.vanish (h : Flat m r s t x y z b c u v w) (hp : Profile x y z) :
    3∣u ∧ 3∣v ∧ 3∣w := by
  obtain ⟨i,hi⟩ := hp.xy
  obtain ⟨j,hj⟩ := hp.xz
  have h3 : 3∣u^2+v^2+w^2 := by
    apply (Int.prime_three.coprime_iff_not_dvd.mpr hp.unit).dvd_of_dvd_mul_left
    refine ⟨3*m^2*(s*b^2+3*m*t*c^2-r*b*c)+i*v^2+j*w^2,?_⟩
    linear_combination h.quadratic+v^2*hi+w^2*hj
  have he := congrArg (Int.cast (R:=ZMod 9)) h.cubic
  push_cast at he
  rw [show (9:ZMod 9)=0 by decide,zero_mul,zero_mul] at he
  have ht : 3*((u:ZMod 9)^2+v^2+w^2)=0 := by
    have hd : (9:ℤ)∣3*(u^2+v^2+w^2) := mul_dvd_mul (dvd_refl 3) h3
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
    push_cast at he
    exact he
  have div (a : ℤ) (hd : 3*(a:ZMod 9)=0) : 3∣a := by
    have hh : (9:ℤ)∣3*a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast;exact hd)
    omega
  obtain ⟨hu,hv,hw⟩ := residue _ _ _ he ht
  exact ⟨div _ hu,div _ hv,div _ hw⟩

theorem Flat.shrink (h : Flat m r s t x y z b c u v w) (hm : ¬3∣m)
    (hp : Profile x y z) :
    ∃ B C U V W, b=3*B ∧ c=3*C ∧ u=3*U ∧ v=3*V ∧ w=3*W ∧ Flat m r s t x y z B C U V W := by
  obtain ⟨⟨U,rfl⟩,⟨V,rfl⟩,⟨W,rfl⟩⟩ := h.vanish hp
  have hh : 3*(U^3+V^3+W^3)=m^2*(b^3+3*m*c^3) := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h.cubic
  have hb : 3∣b := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    apply ((Int.prime_three.coprime_iff_not_dvd.mpr hm).pow_right (n:=2)).dvd_of_dvd_mul_left
    refine ⟨U^3+V^3+W^3-m^3*c^3,?_⟩
    linear_combination -hh
  obtain ⟨B,rfl⟩ := hb
  have hf : U^3+V^3+W^3=9*m^2*B^3+m^3*c^3 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hh
  have hsum : 3∣U^3+V^3+W^3 := by
    have hlin := h.linear
    have lin := congrArg (Int.cast (R:=ZMod 3))
      (show x^2*U+y^2*V+z^2*W=3*m^2*(s^2*(3*B)+3*m*t^2*c-r*(s*c+t*(3*B))) by
        apply mul_left_cancel₀ (by decide : (3:ℤ)≠0); linear_combination hlin)
    push_cast at lin
    have sq (a : ℤ) (ha : ¬3∣a) : (a:ZMod 3)^2=1 := by
      have hd : (a:ZMod 3)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha
      exact (show ∀ u : ZMod 3, u≠0 → u^2=1 by decide) _ hd
    have p := hp.xy
    have q := hp.xz
    have e := hp.unit
    rw [sq x e,sq y (by omega),sq z (by omega),show (3:ZMod 3)=0 by decide] at lin
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    simp only [show ∀ a : ZMod 3, a^3=a by decide]
    simpa using lin
  have hc : 3∣c := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    apply ((Int.prime_three.coprime_iff_not_dvd.mpr hm).pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [hf] at hsum
    obtain ⟨l,hl⟩ := hsum
    exact ⟨l-3*m^2*B^3,by linear_combination hl⟩
  obtain ⟨C,rfl⟩ := hc
  refine ⟨B,C,U,V,W,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · linear_combination hf
  · apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination h.linear
  · apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h.quadratic

#print axioms profile
#print axioms Flat.shrink
end ThreeCubesResearch.IDShift
