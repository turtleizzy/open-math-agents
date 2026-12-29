import Dec29ICNFlexUnit

/-! A unit norm congruent to 1 modulo the cube of the ramified prime
automatically agrees with 1 modulo its fourth power. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open EisensteinResidual FixedGrid

theorem ram_square {s : Eis} (h : ¬rho∣s) : rho ∣ s^2-1 := by
  rw [rho_dvd] at h
  have d : rho ∣ s-1 ∨ rho ∣ s+1 := by
    norm_num [rho_dvd]
    rw [show (1:Eis).re=1 by rfl,show (1:Eis).im=0 by rfl]
    omega
  rw [show s^2-1=(s-1)*(s+1) by ring]
  exact rho_prime.dvd_mul.mpr d

theorem ram_cube (a : Eis) : rho ∣ a^3-a := by
  by_cases h : rho∣a
  · exact dvd_sub (dvd_pow h (by decide)) h
  rw [show a^3-a=a*(a^2-1) by ring]
  exact dvd_mul_of_dvd_right (ram_square h) _

theorem ram_lift {a s : Eis} (hs : ¬rho∣s) (h : rho∣a^3-s^3) :
    rho^4 ∣ a^3-s^3 := by
  obtain ⟨l,hl⟩ := ram_cube a
  obtain ⟨m,hm⟩ := ram_cube s
  obtain ⟨k,hk⟩ := h
  have t : rho∣a-s := ⟨k-l+m,by linear_combination hk-hl+hm⟩
  obtain ⟨u,hu⟩ := t
  have e : a=s+rho*u := by linear_combination hu
  obtain ⟨i,hi⟩ := ram_cube u
  obtain ⟨j,hj⟩ := ram_square hs
  rw [e]
  refine ⟨i-u*j-s*u^2,?_⟩
  linear_combination rho^3 * hi - u*rho^3 * hj +
    (rho*u*s^2+rho^2*u^2*s) * rho_sq

theorem ram_norm {u s a b c : Eis} (hu : ¬rho∣u) (hs : ¬rho∣s)
    (h : rho^3 ∣ norm (rho*u) a b c - s^3) :
    rho^4 ∣ norm (rho*u) a b c - s^3 := by
  have ha : rho∣a^3-s^3 := by
    obtain ⟨l,hl⟩ := h
    obtain ⟨m,hm⟩ := norm_mod rho u a b c
    exact ⟨rho^2*l-m,by linear_combination hl-hm⟩
  obtain ⟨j,hj⟩ := ram_lift hs ha
  obtain ⟨k,hk⟩ := h
  have ht : rho^3 ∣ norm (rho*u) 0 b c := by
    refine ⟨k-rho*j-u*a*b*c,?_⟩
    unfold norm at *
    linear_combination hk-hj + rho*u*a*b*c*rho_sq
  obtain ⟨_,⟨b,rfl⟩,⟨c,rfl⟩⟩ := norm_strip rho_prime hu ht
  refine ⟨j+u*b^3+rho*u^2*c^3+rho*u*a*b*c,?_⟩
  unfold norm
  linear_combination hj - rho^3*u*a*b*c*rho_sq

theorem ram_ratio {u x y : Eis} (hu : ¬rho∣u) (hy : ¬rho∣y)
    (h : Integral (rho*u) x y) (d : rho^3∣x-y) : rho^4∣x-y := by
  obtain ⟨a,b,c,s,hs,e⟩ := unit_denominator rho_prime
    (by norm_num [norm_formula,rho]) hu hy h
  have t : rho^3∣norm (rho*u) a b c-s^3 := by
    apply (rho_prime.coprime_iff_not_dvd.mpr hy).pow_left.dvd_of_dvd_mul_left
    rw [show y*(norm (rho*u) a b c-s^3)=(x-y)*s^3 by linear_combination -e]
    exact dvd_mul_of_dvd_left d _
  obtain ⟨k,hk⟩ := ram_norm hu hs t
  apply ((rho_prime.coprime_iff_not_dvd.mpr hs).pow_right (n:=3)).pow_left.dvd_of_dvd_mul_right
  exact ⟨y*k,by linear_combination e+y*hk⟩

#print axioms ram_lift
#print axioms ram_norm
#print axioms ram_ratio
end ThreeCubesResearch.ICN.Section.Flex
