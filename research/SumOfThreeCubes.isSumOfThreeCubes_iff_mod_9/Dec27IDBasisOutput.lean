import Dec27IDBasisTotal
import Dec27IDTotalDen

/-! Rational output from a regular integral multiplication table. -/
namespace ThreeCubesResearch.ID.Basis.Table

open TotalDen RyleySquareDenominator

variable (t : ThreeCubesResearch.ID.Basis.Table)

def Chart (A B : ℚ) : Prop := t.c*A=(t.b:ℚ)*t.P ∧ t.b*B=(t.c:ℚ)*t.Q

theorem chart_exists (hr : t.Regular) : ∃ A B : ℚ, t.Chart A B := by
  exact ⟨t.b*t.P/(t.c:ℚ),t.c*t.Q/(t.b:ℚ),by
    have hc : (t.c:ℚ)≠0 := by exact_mod_cast hr.2
    have hb : (t.b:ℚ)≠0 := by exact_mod_cast hr.1
    unfold Chart
    constructor <;> field_simp⟩

theorem chart_product {A B : ℚ} (hr : t.Regular) (hc : t.Chart A B) :
    A*B=(t.P*t.Q:ℤ) := by
  have h : (t.b:ℚ)*t.c≠0 := mul_ne_zero (by exact_mod_cast hr.1) (by exact_mod_cast hr.2)
  apply mul_left_cancel₀ h
  push_cast
  linear_combination (t.b:ℚ)*B*hc.1+(t.b:ℚ)*t.P*hc.2

theorem chart_level {A B : ℚ} {s k : ℤ} (hr : t.Regular) (hc : t.Chart A B)
    (ht : t.Good s k) : A*B*(2*s-A-B)=k := by
  have h := t.relation s
  rw [ht.1,ht.2.1,ht.2.2] at h
  have hq : (t.b:ℚ)*t.c*k-t.P*t.Q*(2*(s:ℚ)*t.b*t.c-(t.b:ℚ)^2*t.P-(t.c:ℚ)^2*t.Q)=0 :=
    by exact_mod_cast (show t.b*t.c*k-t.P*t.Q*(2*s*t.b*t.c-t.b^2*t.P-t.c^2*t.Q)=0 by
      simpa using h)
  apply mul_left_cancel₀ (show (t.b:ℚ)*t.c≠0 from
    mul_ne_zero (by exact_mod_cast hr.1) (by exact_mod_cast hr.2))
  rw [t.chart_product hr hc]
  push_cast
  linear_combination -hq-(t.b:ℚ)*t.P*t.Q*hc.1-(t.c:ℚ)*t.P*t.Q*hc.2

theorem chart_den {A B : ℚ} (hc : t.Chart A B) :
    A.den.lcm B.den ∣ (t.b*t.c).natAbs := by
  have hA : A.den ∣ t.c.natAbs := by
    rw [single]
    rcases le_total 0 t.c with h|h
    · exact ⟨t.b*t.P,by push_cast;rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h];exact hc.1⟩
    exact ⟨-(t.b*t.P),by push_cast;rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h];push_cast;linear_combination -hc.1⟩
  have hB : B.den ∣ t.b.natAbs := by
    rw [single]
    rcases le_total 0 t.b with h|h
    · exact ⟨t.c*t.Q,by push_cast;rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h];exact hc.2⟩
    exact ⟨-(t.c*t.Q),by push_cast;rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h];push_cast;linear_combination -hc.2⟩
  rw [Int.natAbs_mul]
  exact Nat.lcm_dvd (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_left hB _)

theorem cube_level {A B : ℚ} {s k : ℤ} (hr : t.Regular) (hc : t.Chart A B)
    (ht : t.Good s k) :
    ((s:ℚ)-A)^3+((s:ℚ)-B)^3+(A+B-s)^3=(s^3-3*k:ℤ) ∧
      commonDen (s-A) (s-B) (A+B-s) ∣ (t.b*t.c).natAbs := by
  have h : ((s:ℚ)-A)^3+((s:ℚ)-B)^3+(A+B-s)^3=(s^3-3*k:ℤ) := by
    push_cast
    linear_combination -3*t.chart_level hr hc ht
  refine ⟨h,?_⟩
  rw [two_lcm h,show (s:ℚ)-B+(A+B-s)=A by ring,show (s:ℚ)-A+(A+B-s)=B by ring]
  exact t.chart_den hc

#print axioms chart_exists
#print axioms chart_product
#print axioms chart_level
#print axioms chart_den
#print axioms cube_level

end ThreeCubesResearch.ID.Basis.Table
