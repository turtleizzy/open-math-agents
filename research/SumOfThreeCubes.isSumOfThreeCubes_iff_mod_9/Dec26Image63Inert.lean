import Dec26Image63NineHeight

/-! The inert prime case. The descent excludes a pole at three, and the
primary factor is a literal cube. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

variable {p : ℕ} {a b t : ℤ} {x y : ℚ}

theorem inert_sum (hp : p.Prime) (ip : p%3=2)
    (ht : Least (p:ℤ) t) (he : a^3+b^3=(p:ℤ)*t^3) : ¬3∣a+b := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have hab := least_primitive pr ht he
  intro hs
  obtain ⟨s,d,v,hd,_,hv,cs,hn,cp,eq⟩ :=
    over_three (show ¬3∣(p:ℤ) by omega) hab he hs
  exact over_three_norm pr.ne_zero (concentrates_prime pr) ht hd hv cs hn cp eq
    (inert_coprime hp ip cs)

theorem inert_three (hp : p.Prime) (ip : p%3=2)
    (ht : Least (p:ℤ) t) (he : a^3+b^3=(p:ℤ)*t^3) : ¬3∣t := by
  intro h
  have dv : (3:ℤ)∣(a+b)^3 :=
    ⟨(p:ℤ)*(t/3)*t^2+a*b*(a+b),by
      have he' : t=3*(t/3) := by omega
      linear_combination he + (p:ℤ)*t^2*he'⟩
  exact inert_sum hp ip ht he (Int.prime_three.dvd_of_dvd_pow dv)

theorem inert_twisted (hp : p.Prime) (sp : p%9=8)
    (ht : Least (p:ℤ) t) (he : a^3+b^3=(p:ℤ)*t^3) :
    ∃ B : Eis, Twist p 1 t (B^3) := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have ip : p%3=2 := by omega
  have hab := least_primitive pr ht he
  have hs := inert_sum hp ip ht he
  have single := normal_single (Or.inr (show (p:ℤ)%9=8 by omega)) hs he
  obtain ⟨a,b,hab,hs,he,hb⟩ : ∃ a b : ℤ, IsCoprime a b ∧ ¬3∣a+b ∧
      a^3+b^3=(p:ℤ)*t^3 ∧ 3∣b := by
    rcases single with h|h
    · exact ⟨b,a,hab.symm,by rwa [add_comm],by rwa [add_comm],h⟩
    · exact ⟨a,b,hab,hs,he,h⟩
  obtain ⟨u,w,hu,hw,et⟩ := split_coprime_coefficient pr.ne_zero
    (inert_coprime hp ip hab) hab hs he
  let C : Eis := ⟨a,b⟩
  have ce : C.norm=Q a b := norm_formula C
  have hn : ¬3∣Q a b := by
    intro h
    apply hs
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    rw [show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring]
    exact dvd_add h (dvd_mul_right _ _)
  have co : IsCoprime C (star C) :=
    conjugates_coprime hab (Int.prime_three.coprime_iff_not_dvd.mpr hn)
  obtain ⟨B,hB⟩ := pure_cube co (by rw [ce];exact hn) hb (ce.trans hw)
  refine ⟨B,?_⟩
  rw [←hB]
  exact ⟨co,hab,u,w,by rw [ce,hw,Nat.cast_one,one_mul],hu,et⟩

def G (r l : ℤ) := r^3+l^3+3*r^2*l-6*r*l^2

theorem sum_form (B : Eis) : (B^3).re+(B^3).im=G B.re B.im := by
  rw [show B^3=B*B*B by ring]
  simp only [G,re_mul,im_mul]
  ring

theorem inert_form (hp : p.Prime) (sp : p%9=8) (hm : MinimalPair p x y) :
    ∃ r l u : ℤ, IsCoprime r l ∧ 0<u ∧ ¬3∣u ∧ G r l=(p:ℤ)*u^3 ∧
      (x.den:ℤ)=u*Q r l ∧ (p:ℤ)^2*u^9≤4*(x.den:ℤ)^3 := by
  obtain ⟨_,ht,he⟩ := clear hm
  have hz := inert_three hp (by omega) ht he
  obtain ⟨B,_,co,u,w,hn,hs,et⟩ := inert_twisted hp sp ht he
  rw [Nat.cast_one,one_mul,map_pow] at hn
  have ew : B.norm=w := (show Odd 3 by decide).pow_injective hn
  have hw : Q B.re B.im=w := (show B.norm=Q B.re B.im from norm_formula B).symm.trans ew
  have wp : 0≤w := ew ▸ norm_nonneg B
  have td : 0<(x.den:ℤ) := by exact_mod_cast x.den_pos
  have pos : 0<u := by
    by_contra! hu
    exact td.not_ge (et.symm ▸ mul_nonpos_of_nonpos_of_nonneg hu wp)
  have nu : ¬3∣u := fun d => hz (et.symm ▸ dvd_mul_of_dvd_left d _)
  have form : G B.re B.im=(p:ℤ)*u^3 := by rw [←sum_form,hs]
  refine ⟨B.re,B.im,u,factor_primitive co,pos,nu,form,by rw [hw,et],?_⟩
  have h : (p:ℤ)^2*u^6≤4*w^3 := by
    rw [←hn,←map_pow,norm_formula]
    have eq : ((B^3).re+(B^3).im)^2=((p:ℤ)*u^3)^2 := congrArg (fun z:ℤ => z^2) hs
    linear_combination -eq + 3*sq_nonneg ((B^3).re-(B^3).im)
  rw [et]
  linear_combination u^3*h

theorem inert_lower (hp : p.Prime) (sp : p%9=8) (he : x^3+y^3=(p:ℚ)) :
    p^2≤4*x.den^3 := by
  obtain ⟨a,b,ha⟩ := minimal ⟨x,y,he⟩
  obtain ⟨r,l,u,_,pos,_,_,_,h⟩ := inert_form hp sp ha
  have le : 1≤u^9 := one_le_pow₀ (by omega)
  have H : (p:ℤ)^2≤4*(a.den:ℤ)^3 :=
    (le_mul_of_one_le_right (by positivity) le).trans h
  have H' : p^2≤4*a.den^3 := by exact_mod_cast H
  exact H'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha.2 x y he) _))

end ThreeCubesResearch.PrimeImage
