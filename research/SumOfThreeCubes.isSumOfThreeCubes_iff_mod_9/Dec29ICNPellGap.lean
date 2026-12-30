import Dec29ICNPell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A gap between two integral first marks with the same cube class. -/

namespace ThreeCubesResearch.ICN.Pell

theorem gap {n a b d r s : ℤ} (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (hrs : r<s)
    (he : n+a^3=d*r^3) (hf : n+b^3=d*s^3) :
    a^2 < n*s := by
  have hs : 0<s := hr.trans hrs
  let q := (b*r)^2 + b*r*(a*s) + (a*s)^2
  have eq : (b*r-a*s)*q = n*(s^3-r^3) := by
    unfold q
    linear_combination -s^3*he+r^3*hf
  have hsr : r^3<s^3 := by
    have h := mul_pos (sub_pos.mpr hrs)
      (show 0 < s^2+s*r+r^2 by positivity)
    linarith
  have hq : 0<q := by unfold q; positivity
  have hba : 0<b*r-a*s := by
    apply pos_of_mul_pos_left _ hq.le
    rw [eq]
    exact mul_pos hn (sub_pos.mpr hsr)
  have h1 : 1≤b*r-a*s := by omega
  have h2 := mul_le_mul_of_nonneg_right h1 hq.le
  have hl : (a*s)^2 < q := by
    unfold q
    linarith [show 0 < (b*r)^2+b*r*(a*s) by positivity]
  apply lt_of_mul_lt_mul_right _ (show 0≤s^2 by positivity)
  linarith [show 0 < n*r^3 by positivity]

#print axioms gap

end ThreeCubesResearch.ICN.Pell
