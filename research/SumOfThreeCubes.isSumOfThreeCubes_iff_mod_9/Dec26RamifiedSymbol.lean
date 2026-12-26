import Dec26Image63Supplement

/-! The supplementary character at three, recorded in the Eisenstein basis.
Its value is represented by the second coefficient of a cube root of unity. -/
namespace ThreeCubesResearch.RamifiedSymbol
open EisensteinResidual QuadraticAlgebra CubicJacobi PrimeImage

def Ramified (C A : Eis) : Prop :=
  A^3=1 ∧ C.im ≡ 3*C.re*A.im [ZMOD 9]

variable {C D A B : Eis}

theorem eq_one {A : Eis} (h : A^3=1) (hi : 3∣A.im) : A=1 := by
  obtain ⟨i,hi',rfl⟩ := primitive_root.eq_pow_of_pow_eq_one h
  interval_cases i <;> revert hi <;> decide +kernel

theorem im_prod (ha : A^3=1) (hb : B^3=1) :
    (A*B).im ≡ A.im+B.im [ZMOD 3] := by
  obtain ⟨i,hi,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one ha
  obtain ⟨j,hj,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one hb
  interval_cases i <;> interval_cases j <;> decide +kernel

theorem primary (h : Ramified C A) : 3∣C.im := by
  have := Int.modEq_iff_dvd.mp h.2
  have : 3*C.re*A.im=3*(C.re*A.im) := by ring
  omega

theorem mul (h : Ramified C A) (k : Ramified D B) :
    Ramified (C*D) (A*B) := by
  have hp := im_prod h.1 k.1
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp h.2
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp k.2
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp hp
  obtain ⟨i,hi⟩ := primary h
  obtain ⟨j,hj⟩ := primary k
  refine ⟨by rw [mul_pow,h.1,k.1,one_mul],Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨C.re*v+D.re*u-C.re*D.re*w+i*j*(1-3*(A*B).im),?_⟩
  rw [re_mul,im_mul C D]
  have ij : C.im*D.im=9*i*j := by rw [hi,hj];ring
  linear_combination D.re*hu + C.re*hv - 3*C.re*D.re*hw + (1-3*(A*B).im)*ij

theorem conj (h : Ramified C A) : Ramified (star C) (star A) := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp h.2
  obtain ⟨i,hi⟩ := primary h
  refine ⟨by rw [←star_pow,h.1,star_one],Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨i*A.im-u,?_⟩
  simp only [im_star,re_star]
  linear_combination -hu + 3*A.im*hi

theorem scalar (hi : C.im=0) : Ramified C 1 := by
  refine ⟨one_pow _,?_⟩
  simp [hi]

theorem trivial (h : Ramified C A) (hn : ¬3∣C.norm) (hi : 9∣C.im) : A=1 := by
  have hr : ¬3∣C.re := by
    intro hd
    apply hn
    rw [norm_formula]
    exact dvd_add (dvd_sub (dvd_pow hd (by decide)) (dvd_mul_of_dvd_left hd _))
      (dvd_pow (primary h) (by decide))
  have he := Int.modEq_iff_dvd.mp h.2
  have hm : 3*C.re*A.im=3*(C.re*A.im) := by ring
  exact eq_one h.1 ((Int.prime_three.dvd_or_dvd
    (show 3∣C.re*A.im by omega)).resolve_left hr)

theorem jacobi {p : ℕ} [Fact p.Prime] (sp : p%3=1) {χ : MulChar (ZMod p) Eis}
    (ho : orderOf χ=3) : Ramified (jacobiSum χ χ) (χ 3) := by
  have ne : (3:ZMod p)≠0 := by
    have hh : ((3:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three]
      omega
    exact_mod_cast hh
  exact ⟨char_cube ho ne,supplement_explicit ho sp⟩

end ThreeCubesResearch.RamifiedSymbol
