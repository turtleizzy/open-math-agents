import Dec26DyadicCubes
import Mathlib.Data.Rat.Lemmas

/-! A necessary prime divisor for an odd total of the two numerators.
No restriction on the multiplicity of primes in the original coefficient. -/
namespace ThreeCubesResearch.DyadicNorm

theorem remove_cube {D p d : ℤ} (h : TwoClass D) (he : D=p^3*d) :
    TwoClass d := by
  have h' : D%9=(p^3%9*(d%9))%9 := by rw [he,Int.mul_emod]
  unfold TwoClass at *
  rcases cubic p with h0|h0|h0 <;> rw [h0.2] at h' <;> omega

theorem even_sum {a b D t : ℤ} (good : Supported D) (hd : TwoClass D)
    (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  by_cases hab : IsCoprime a b
  · exact primitive good hd hab eq
  obtain ⟨p,hp,⟨x,hx⟩,⟨y,hy⟩⟩ := common_prime hab
  have hs : a+b=(p:ℤ)*(x+y) := by rw [hx,hy,mul_add]
  by_cases hz : x+y=0
  · rw [hs,hz,mul_zero]; exact dvd_zero _
  have small : (x+y).natAbs < (a+b).natAbs := by
    rw [hs,Int.natAbs_mul,Int.natAbs_natCast]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hz)
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hpc := pow_ne_zero 3 hpr.ne_zero
  have mult : (p:ℤ)^3*(x^3+y^3)=D*t^3 := by
    rw [hx,hy] at eq
    linear_combination eq
  rw [hs]
  apply dvd_mul_of_dvd_right
  by_cases ht : (p:ℤ)∣t
  · obtain ⟨u,hu⟩ := ht
    have he : x^3+y^3=D*u^3 := by
      apply mul_left_cancel₀ hpc
      rw [hu] at mult
      linear_combination mult
    exact even_sum good hd he
  · have cop : IsCoprime ((p:ℤ)^3) (t^3) :=
      (hpr.coprime_iff_not_dvd.mpr ht).pow_left.pow_right
    obtain ⟨d,he⟩ := cop.dvd_of_dvd_mul_right ⟨x^3+y^3,mult.symm⟩
    have hg : Supported d := fun l hl hi dv =>
      good l hl hi (dvd_trans dv ⟨(p:ℤ)^3,by rw [he];ring⟩)
    have e' : x^3+y^3=d*t^3 := by
      apply mul_left_cancel₀ hpc
      rw [he] at mult
      linear_combination mult
    exact even_sum hg (remove_cube hd he) e'
termination_by (a+b).natAbs
decreasing_by all_goals exact small

theorem even_den {a b D t : ℤ} (good : Supported D) (hd : TwoClass D)
    (odd : ¬2∣D) (eq : a^3+b^3=D*t^3) : 2 ∣ t := by
  have hv : (2:ℤ)∣D*t^3 := by
    rw [←eq, show a^3+b^3=(a+b)*(a^2-a*b+b^2) by ring]
    exact dvd_mul_of_dvd_left (even_sum good hd eq) _
  exact Int.prime_two.dvd_of_dvd_pow ((Int.prime_two.dvd_or_dvd hv).resolve_left odd)

theorem both_even {D : ℤ} (good : Supported D) (hd : TwoClass D) (odd : ¬2∣D)
    {x y : ℚ} (eq : x^3+y^3=D) : 2 ∣ x.den ∧ 2 ∣ y.den := by
  have den : x.den=y.den := by
    apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
    have he : x^3=(D:ℚ)-y^3 := eq_sub_iff_add_eq.mpr eq
    simpa only [Rat.intCast_sub_den,Rat.den_pow] using congrArg Rat.den he
  have clear : x.num^3+y.num^3=D*(x.den:ℤ)^3 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←den,←eq]
    ring
  have h : 2 ∣ x.den := by exact_mod_cast even_den good hd odd clear
  exact ⟨h,den ▸ h⟩

/-- Every odd integral residual in the two signed classes has a split prime
factor outside the form u²+27v², even allowing a rational pair integral at 2. -/
theorem missing_prime {D : ℤ} (hd : TwoClass D) (odd : ¬2∣D) {x y : ℚ}
    (eq : x^3+y^3=D) (unit : ¬2∣x.den) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ)∣D ∧ ¬Principal p := by
  by_contra! h
  exact unit (both_even h hd odd eq).1

end ThreeCubesResearch.DyadicNorm
