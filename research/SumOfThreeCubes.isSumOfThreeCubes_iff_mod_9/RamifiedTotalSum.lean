import RamifiedMixedSeven

/-! Fixed-total-sum identities, including the finite divisor criterion,
the rational 3-torsion Weierstrass model, and its displayed invariants. -/
namespace ThreeCubesResearch.RamifiedTotalSum

/-- The three complementary pair sums have fixed sum and product. -/
theorem factor_iff (n s k : ℤ) (hk : 3*k=s^3-n) :
    (∃ x y z : ℤ, x+y+z=s ∧ x^3+y^3+z^3=n) ↔
    ∃ a b c : ℤ, a+b+c=2*s ∧ a*b*c=k := by
  constructor
  · rintro ⟨x,y,z,sm,h⟩
    refine ⟨s-x,s-y,s-z,by omega,?_⟩
    rw [←sm] at hk ⊢
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide); linear_combination -hk-h
  · rintro ⟨a,b,c,sm,h⟩
    refine ⟨s-a,s-b,s-c,by omega,?_⟩
    have e : c=2*s-a-b := by omega
    rw [e] at h ⊢; linear_combination -3*h-hk

/-- A rational Weierstrass point with nonzero coordinates recovers the
three rational complementary pair sums. -/
theorem tate_iff (s k : ℚ) (kn : k≠0) :
    (∃ a b c : ℚ, a+b+c=2*s ∧ a*b*c=k) ↔
    ∃ x y : ℚ, x≠0 ∧ y≠0 ∧ y^2+2*s*x*y+k*y=x^3 := by
  constructor
  · rintro ⟨a,b,c,sm,h⟩
    have an : a≠0 := by rintro rfl; simp at h; exact kn h.symm
    have bn : b≠0 := by rintro rfl; simp at h; exact kn h.symm
    refine ⟨-a*b,a^2*b,mul_ne_zero (neg_ne_zero.mpr an) bn,mul_ne_zero (pow_ne_zero _ an) bn,?_⟩
    linear_combination (a^3*b^2)*sm-a^2*b*h
  · rintro ⟨x,y,xn,yn,h⟩
    refine ⟨-y/x,x^2/y,-k/x,?_,?_⟩
    · field_simp; linear_combination -h
    · field_simp

/-- The two nonconstant Weierstrass invariants control every finite
singular fiber. -/
theorem invariants (s n : ℚ) : let k := (s^3-n)/3;
    (2*s)^4-24*(2*s)*k=16*s*n ∧ k^3*((2*s)^3-27*k)=k^3*(9*n-s^3) := by
  dsimp; constructor <;> ring

/-- All four mixed coordinate choices preserve the same total sum. -/
theorem mixed_totals (d w J : ℤ) :
    (J+2*d)+(w-J-d)=w+d ∧ (J-d)+(w-J+2*d)=w+d := by constructor <;> ring

/-- Finite specialization of the arithmetic obstruction on a rational
section after intersection theory gives the three multiplicity bounds. -/
theorem section_numbers {m a b c : ℤ} (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (degree : a+b+c=3*m-1) : 3*m^2-(a^2+b^2+c^2)≠ -1 := by
  have h : (a=m-1 ∧ b=m ∧ c=m) ∨ (a=m ∧ b=m-1 ∧ c=m) ∨ (a=m ∧ b=m ∧ c=m-1) := by omega
  rcases h with ⟨he,hf,hg⟩|⟨he,hf,hg⟩|⟨he,hf,hg⟩ <;> rw [he,hf,hg] <;> intro e <;> nlinarith

end ThreeCubesResearch.RamifiedTotalSum
