import ResidualOrderSupport

/-! Odd residuals at odd scale force a split prime outside the principal
binary quadratic form X²+27Y². Modulo seven a second conductor constrains
every pair whose coordinates have different divisibility by seven. -/

namespace ThreeCubesResearch.ResidualParitySupport
open QuadraticAlgebra EisensteinResidual EisensteinCube ResidualNormClasses ResidualOrderSupport

def PrincipalForm (p : ℕ) : Prop := ∃ x y : ℤ, (p:ℤ)=x^2+27*y^2

theorem conductor_six (p : ℕ) : ResidualOrderSupport.PrincipalForm 6 p ↔ PrincipalForm p := by
  constructor
  · rintro ⟨x,y,H⟩;refine ⟨x-3*y,y,?_⟩;push_cast at H;linear_combination H
  · rintro ⟨x,y,H⟩;refine ⟨x+3*y,y,?_⟩;push_cast;linear_combination H

theorem odd_scale {n x y z u : ℤ} {m : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (odd : m%2=1) (ou : ¬2∣u) (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=n) (eq : z^3+(m:ℤ)*u^3=n) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p∣m ∧ ¬PrincipalForm p := by
  obtain ⟨g,v,d,t,_,_,gu,cop,er,pos,dv,dc,hr,hi⟩ := ramified hn free rep eq
  have nv : (v:ZMod 2)≠0 := fun h => ou (gu ▸ dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp h) _)
  have parity := ResidualNormSieve.class_parity nv d t cop er
  change (m:ℤ)%2=(d.re+d.im)%2 at parity
  have off : ¬Axis 6 d := by rintro (a|b|difference) <;> norm_num at * <;> omega
  obtain ⟨p,prime,mod3,dp,form⟩ := split_factor dc pos hr hi off
  exact ⟨p,prime,mod3,by exact_mod_cast (dvd_trans dp dv),fun H => form ((conductor_six p).2 H)⟩

theorem odd_cofactor {m : ℕ} {x y z u : ℤ} (odd : m%2=1) (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=114) (eq : z^3+(m:ℤ)*u^3=114) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p∣m ∧ ¬PrincipalForm p := by
  apply odd_scale (Or.inr (by decide)) odd _ free rep eq
  rintro ⟨s,rfl⟩
  have E := congrArg (fun t : ℤ=>(t:ZMod 8)) eq
  have bad : ∀ z m s : ZMod 8, z^3+m*(2*s)^3≠114 := by decide +kernel
  exact bad _ _ _ (by simpa using E)

private theorem same_seven (d t : Eis) (g : ℤ) (same : d.re≡d.im [ZMOD 7]) :
    (7∣g*(d*t^3).re ↔ 7∣g*(d*t^3).im) := by
  have cast : (d.re:ZMod 7)=d.im := (ZMod.intCast_eq_intCast_iff ..).2 same
  have E : ∀ g j r s : ZMod 7,
      let R := r^3+s^3-3*r*s^2
      let S := 3*r*s*(r-s)
      g*(j*R-j*S)=0 ↔ g*(j*S+j*R-j*S)=0 := by decide +kernel
  rw [show (7∣g*(d*t^3).re) ↔ ((g*(d*t^3).re:ℤ):ZMod 7)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).symm,
      show (7∣g*(d*t^3).im) ↔ ((g*(d*t^3).im:ℤ):ZMod 7)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).symm,
      (coordinates d t).1,(coordinates d t).2]
  simp only [realCube,imagCube,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,cast]
  exact E _ _ _ _

theorem seven_mixed {n x y z u : ℤ} {m : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (mixed : ¬(7∣x ↔ 7∣y)) (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=n) (eq : z^3+(m:ℤ)*u^3=n) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p∣m ∧ ¬ResidualOrderSupport.PrincipalForm 21 p := by
  obtain ⟨g,v,d,t,gx,gy,_,_,_,pos,dv,dc,hr,hi⟩ := ramified hn free rep eq
  have off : ¬Axis 21 d := by
    rintro (re|im|diff)
    · norm_num at re;omega
    · norm_num at im;omega
    · apply mixed
      rw [gx,gy]
      exact same_seven d t g (by change d.re%7=d.im%7;norm_num at diff;omega)
  obtain ⟨p,hp,h3,dp,hf⟩ := split_factor dc pos hr hi off
  exact ⟨p,hp,h3,by exact_mod_cast (dvd_trans dp dv),hf⟩

theorem seven_at_114 {m : ℕ} {x y z u : ℤ} (unit : ¬7∣z) (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=114) (eq : z^3+(m:ℤ)*u^3=114) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p∣m ∧ ¬ResidualOrderSupport.PrincipalForm 21 p := by
  apply seven_mixed (Or.inr (by decide)) _ free rep eq
  intro same
  have hz : (z:ZMod 7)≠0 := fun h => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd z 7).1 h)
  have H : (x:ZMod 7)=0 ↔ (y:ZMod 7)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).trans (same.trans (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).symm)
  have tbl : ∀ x y z : ZMod 7, x^3+y^3+z^3=114 → (x=0 ↔ y=0) → z=0 := by decide +kernel
  apply hz (tbl _ _ _ _ H)
  exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod 7)) rep

end ThreeCubesResearch.ResidualParitySupport
