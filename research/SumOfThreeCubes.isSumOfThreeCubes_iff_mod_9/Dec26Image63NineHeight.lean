import Dec26Image63NinePrime

/-! A lower bound on every rational denominator on the inactive branch,
and an exact primitive binary cubic for counting small denominators. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

def F (r l : ℤ) := r^3+l^3-3*r^2*l

theorem cubic_form (B : Eis) : (B^3).re-(B^3).im=F B.re B.im := by
  rw [show B^3=B*B*B by ring]
  simp only [F,re_mul,im_mul]
  ring

theorem factor_primitive {B : Eis} (h : IsCoprime (B^3).re (B^3).im) :
    IsCoprime B.re B.im := by
  obtain ⟨x,y,h⟩ := h
  rw [show B^3=B*B*B by ring] at h
  simp only [re_mul,im_mul] at h
  exact ⟨x*(B.re^2-3*B.im^2)+3*y*B.im*(B.re-B.im),x*B.im^2,by linear_combination h⟩

variable {p : ℕ} {x y : ℚ}

theorem inactive_form (hp : p.Prime) (sp : p%9=1) (nc : ∀ x : ZMod p, x^3≠3)
    (hm : MinimalPair (9*p) x y) :
    ∃ r l u : ℤ, IsCoprime r l ∧ 0<u ∧ ¬3∣u ∧ F r l=(p:ℤ)*u^3 ∧
      (x.den:ℤ)=u*Q r l ∧ 3*(p:ℤ)^2*u^9≤4*(x.den:ℤ)^3 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,ht,he⟩ := clear hm
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht he
  have hz : ¬3∣(x.den:ℤ) := nine_three (by omega) nc ht he
  obtain ⟨C,B,h1|h2⟩ := nine_mark (by omega) nc ht he
  · obtain ⟨_,⟨_,co,u,w,hn,hs,et⟩,e⟩ := h1
    rw [Nat.cast_one,one_mul] at hn
    rw [e,map_pow] at hn
    have ew : B.norm=w := (show Odd 3 by decide).pow_injective hn
    have hw : Q B.re B.im=w := (show B.norm=Q B.re B.im from norm_formula B).symm.trans ew
    have wp : 0≤w := ew ▸ norm_nonneg B
    have td : 0<(x.den:ℤ) := by exact_mod_cast x.den_pos
    have pos : 0<u := by
      by_contra! hu
      exact td.not_ge (et.symm ▸ mul_nonpos_of_nonpos_of_nonneg hu wp)
    have nu : ¬3∣u := fun d => hz (et.symm ▸ dvd_mul_of_dvd_left d _)
    have form : F B.re B.im=(p:ℤ)*u^3 := by rw [←cubic_form,←e,hs]
    refine ⟨B.re,B.im,u,factor_primitive (by rw [←e];exact co),pos,nu,form,
      by rw [hw,et],?_⟩
    have h : 3*(p:ℤ)^2*u^6≤4*w^3 := by
      rw [←hn,←map_pow,←e,norm_formula]
      have eq : (C.re-C.im)^2=((p:ℤ)*u^3)^2 := congrArg (fun z:ℤ => z^2) hs
      linear_combination -3*eq + sq_nonneg (C.re+C.im)
    rw [et]
    linear_combination u^3*h
  · obtain ⟨_,χ,ho,hχ,_⟩ := h2
    have n3 : (3:ZMod p)≠0 := by
      exact_mod_cast (show ((3:ℕ):ZMod p)≠0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_three];omega)
    have hh : χ 3=1 := hχ.trans ((primitive_root.pow_eq_one_iff_dvd _).mpr (by omega))
    obtain ⟨u,hu⟩ := (kernel_iff ho n3).mp hh
    exact (nc u hu).elim

theorem inactive_lower (hp : p.Prime) (sp : p%9=1) (nc : ∀ x : ZMod p, x^3≠3)
    (he : x^3+y^3=9*(p:ℚ)) : 3*p^2≤4*x.den^3 := by
  have eq : x^3+y^3=((9*p:ℕ):ℚ) := by simpa using he
  obtain ⟨a,b,ha⟩ := minimal ⟨x,y,eq⟩
  obtain ⟨r,l,u,_,pos,_,_,_,h⟩ := inactive_form hp sp nc ha
  have le : 1≤u^9 := one_le_pow₀ (by omega)
  have H : 3*(p:ℤ)^2≤4*(a.den:ℤ)^3 :=
    (le_mul_of_one_le_right (by positivity) le).trans h
  have H' : 3*p^2≤4*a.den^3 := by exact_mod_cast H
  exact H'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha.2 x y eq) _))

end ThreeCubesResearch.PrimeImage
