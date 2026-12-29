import Dec29ICNFlexClear
import Dec28EBRamPrime

/-! At an Eisenstein parameter p*u, a norm ratio with unit denominator
has an integral expression with a unit cube denominator at p. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open EisensteinResidual

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem norm_mod (p u a b c : R) :
    p ∣ norm (p*u) a b c - a^3 := by
  exact ⟨u*b^3+p*u^2*c^3-3*u*a*b*c,by unfold norm;ring⟩

theorem norm_strip {p u a b c : R} (hp : Prime p) (hu : ¬p∣u)
    (h : p^3 ∣ norm (p*u) a b c) : p∣a ∧ p∣b ∧ p∣c := by
  obtain ⟨t,h⟩ := h
  have ha : p∣a := by
    apply hp.dvd_of_dvd_pow (n:=3)
    have h1 : p∣norm (p*u) a b c := by rw [h];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    exact (dvd_sub_right h1).mp (norm_mod p u a b c)
  obtain ⟨a,rfl⟩ := ha
  unfold norm at h
  have hb : p∣b := by
    apply hp.dvd_of_dvd_pow (n:=3)
    apply Or.resolve_left _ hu
    apply hp.dvd_or_dvd
    refine ⟨p*t-p*a^3-u^2*c^3+3*u*a*b*c,?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination h
  obtain ⟨b,rfl⟩ := hb
  have hc : p∣c := by
    apply hp.dvd_of_dvd_pow (n:=3)
    apply Or.resolve_left _ (show ¬p∣u^2 from fun d=>hu (hp.dvd_of_dvd_pow d))
    apply hp.dvd_or_dvd
    refine ⟨t-a^3-p*u*b^3+3*u*a*b*c,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination h
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,hc⟩

theorem unit_denominator {p u x y : Eis} (hp : Prime p) (hs : 1<p.norm)
    (hu : ¬p∣u) (hy : ¬p∣y) (h : Integral (p*u) x y) :
    ∃ a b c s : Eis, ¬p∣s ∧ x*s^3=y*norm (p*u) a b c := by
  obtain ⟨a,b,c,s,nz,h⟩ := h
  induction k : s.norm.toNat using Nat.strong_induction_on generalizing a b c s with
  | h j ih =>
    by_cases d : p∣s
    · obtain ⟨s,rfl⟩ := d
      have h1 : p^3 ∣ norm (p*u) a b c := by
        apply (hp.coprime_iff_not_dvd.mpr hy).pow_left.dvd_of_dvd_mul_left
        rw [←h,mul_pow]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := norm_strip hp hu h1
      have sn := (mul_ne_zero_iff.mp nz).2
      have lt : s.norm.toNat < j := by
        rw [←k,map_mul]
        have sp := norm_pos sn
        have := lt_mul_of_one_lt_left (norm_pos sn) hs
        omega
      refine ih _ lt (a:=a) (b:=b) (c:=c) (s:=s) sn ?_ rfl
      apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
      unfold norm at h ⊢
      linear_combination h
    exact ⟨a,b,c,s,d,h⟩

theorem square_parameter {p u x y : R} (hu : u≠0) (h : Integral (p^2*u) x y) :
    Integral (p*u^2) x y := by
  obtain ⟨a,b,c,s,hs,e⟩ := h
  refine ⟨u*a,p*u*c,b,u*s,mul_ne_zero hu hs,?_⟩
  unfold norm at e ⊢
  linear_combination u^3 * e

omit [IsDomain R] in
theorem cube_parameter {p u x y : R} (h : Integral (p^3*u) x y) : Integral u x y := by
  obtain ⟨a,b,c,s,hs,e⟩ := h
  refine ⟨a,p*b,p^2*c,s,hs,?_⟩
  unfold norm at e ⊢
  linear_combination e

#print axioms square_parameter
#print axioms cube_parameter
#print axioms norm_strip
#print axioms unit_denominator
end ThreeCubesResearch.ICN.Section.Flex
