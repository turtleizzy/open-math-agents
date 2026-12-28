import Dec27GEOrbitMoment

/-! Amplifying the elementary second moment along a sixth-power orbit. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit
open Finset

variable {q : ℕ} [Fact q.Prime]

theorem scale (c t : ZMod q) (ht : t≠0) : hits D (t^6*c)=hits D c := by
  let e := Equiv.prodCongr (Equiv.mulLeft₀ (t^2) (pow_ne_zero _ ht))
    (Equiv.mulLeft₀ (t^3) (pow_ne_zero _ ht))
  unfold hits
  rw [←e.sum_comp (fun z => if D z=t^6*c then (1:ℤ) else 0)]
  refine sum_congr rfl fun z _ => ?_
  have h : D (e z)=t^6*D z := by
    change 4*(t^2*z.1)^3+3*(t^3*z.2)^2=t^6*(4*z.1^3+3*z.2^2)
    ring
  simp only [h,mul_right_inj' (pow_ne_zero _ ht)]

theorem amplify (hq : 5≤q) (c : ZMod q) (hc : c≠0) :
    ((q:ℤ)-1)*(hits D c-q)^2 ≤ 12*(q:ℤ)^2 := by
  let v (b : ZMod q) := (hits D b-(q:ℤ))^2
  let f (t : ZMod q) := t^6*c
  have h (b : ZMod q) : hits f b ≤ 6 := by
    have e (t : ZMod q) : f t=b ↔ t^6=b/c := (eq_div_iff hc).symm
    have k := powers 6 (by decide) (b/c)
    unfold hits at k ⊢
    simp_rw [e]
    exact k
  calc
    _ = ∑ t : ZMod q, (v c - if t=0 then v c else 0) := by
      simp [sum_sub_distrib,v,ZMod.card];ring
    _ ≤ ∑ t : ZMod q, v (f t) := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : t=0
      · rw [if_pos ht,sub_self]
        exact sq_nonneg _
      · simp [v,f,ht,scale c t ht]
    _ = ∑ b : ZMod q, hits f b*v b := (hits_sum f v).symm
    _ ≤ ∑ b : ZMod q, 6*v b := sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum]
      unfold v
      linarith only [variance hq]

theorem dense (hq : 173≤q) (c : ZMod q) (hc : c≠0) :
    2*(q:ℤ)+33 < 3*hits D c := by
  by_contra! ge
  have a := amplify (by omega) c hc
  have b : (173:ℤ)≤q := by omega
  have d : ((q:ℤ)-33)^2 ≤ 9*(hits D c-q)^2 := by
    nlinarith only [mul_nonneg (show 0≤2*(q:ℤ)+33-3*hits D c by omega)
      (show 0≤4*(q:ℤ)-33-3*hits D c by omega)]
  have e := mul_le_mul_of_nonneg_left d (show 0≤(q:ℤ)-1 by omega)
  have b1 : 0≤(q:ℤ)-173 := by omega
  nlinarith only [a,e,b1,sq_nonneg ((q:ℤ)-173),pow_nonneg b1 3]

#print axioms dense
end ThreeCubesResearch.GURec.State.Shift.Orbit
