import Dec27IDBasisOutput
import TotalSumTorsionIdentity

/-! The third complement detects all denominators, and a unit product
reduces this detection to the two mixed structure constants. -/

namespace ThreeCubesResearch.ID.Basis

open TotalDen

theorem clears_iff {A B : ℚ} {m s k : ℤ} (he : A*B=m)
    (hk : A*B*(2*s-A-B)=k) (hm : m≠0) (h : ℕ) :
    A.den.lcm B.den ∣ h ↔ m ∣ h*k := by
  rw [Nat.lcm_dvd_iff,single,single]
  rw [he] at hk
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨2*h*s-x-y,?_⟩
    have hq : (h:ℚ)*k=m*(2*(h:ℚ)*s-x-y) := by
      linear_combination -(h:ℚ)*hk-(m:ℚ)*hx-(m:ℚ)*hy
    exact_mod_cast hq
  rintro ⟨z,hz⟩
  have hq : (h:ℚ)*k=m*z := by exact_mod_cast hz
  have hs : (h:ℚ)*A+h*B+(0:ℚ)=(2*h*s-z:ℤ) := by
    apply mul_left_cancel₀ (show (m:ℚ)≠0 by exact_mod_cast hm)
    push_cast
    linear_combination -(h:ℚ)*hk-hq
  have hp : (h:ℚ)*A*(h*B)=(h^2*m:ℤ) := by
    push_cast
    linear_combination (h:ℚ)^2*he
  obtain ⟨x,y,_,hx,hy,_⟩ := TotalSumTorsionIdentity.integral_pair_products
    _ _ _ _ _ 0 0 hs hp (by simp) (by simp)
  exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩

theorem supports {A B : ℚ} {s k r : ℤ} {t : Table}
    (ht : t.Good s k) (hr : t.Regular) (hc : t.Chart A B)
    (hp : Prime r) (hk : ¬r ∣ k) :
    r ∣ (A.den.lcm B.den : ℕ) ↔ r ∣ t.b*t.c := by
  have h1 := t.chart_product hr hc
  have h2 := t.chart_level hr hc ht
  constructor
  · intro he
    have h := t.chart_den hc
    exact dvd_trans he (Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact h))
  intro he
  have hm : t.P*t.Q≠0 := by
    intro hz
    rw [h1,hz,Int.cast_zero,zero_mul] at h2
    have h : k=0 := by exact_mod_cast h2.symm
    exact hk (h.symm ▸ dvd_zero _)
  have hd := (clears_iff h1 h2 hm _).mp (dvd_refl (A.den.lcm B.den))
  have hh : r ∣ t.P*t.Q := by
    rcases hp.dvd_mul.mp he with hb|hd
    · exact hb.trans (t.divides ht).1
    exact hd.trans (t.divides ht).2
  exact (hp.dvd_mul.mp (hh.trans hd)).resolve_right hk

#print axioms clears_iff
#print axioms supports
end ThreeCubesResearch.ID.Basis
