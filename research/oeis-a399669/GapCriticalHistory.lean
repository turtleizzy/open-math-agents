import GapPrimeSieveGrowth
import PositiveProportion

/-! Prime shifts remove only a controlled part of the available Goldbach mass
even when the forbidden history has a small positive logarithmic length. -/
namespace A399669
open Finset Filter Real Topology

private lemma new_subset_zero (H n : ℕ) : newAcross H n⊆newAcross 0 n := by
  intro p hp
  obtain ⟨hr,hp,hq,_⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨hr,hp,hq,by simp⟩

/-- A point which was rich at the higher threshold either stays rich, lies
in the excluded initial interval, or loses at least the threshold difference. -/
private theorem count_loss (m a X H : ℕ) (S U : ℝ) (hU : 0≤U) :
    (((richAbove 0 m a X (S+U)).card:ℝ)-(richAbove H m a X S).card-H)*U ≤
      (previousMass 0 1 0 0 X:ℝ)-previousMass H 1 0 0 X := by
  classical
  let I := (range (X+1)).filter fun n => 0<n
  let loss (n : ℕ) := ((newAcross 0 n).card:ℝ)-(newAcross H n).card
  let F := I.filter fun n => U≤loss n
  let G := richAbove H m a X S
  have hsub : richAbove 0 m a X (S+U) ⊆ (G∪Icc 1 H)∪F := by
    intro n hn
    obtain ⟨hi,h0,he,hbefore⟩ := mem_filter.1 hn
    by_cases hl : n≤H
    · exact mem_union_left _ (mem_union_right _ (mem_Icc.2 ⟨h0,hl⟩))
    by_cases ht : S<((newAcross H n).card:ℝ)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hi,lt_of_not_ge hl,he,ht⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hi,h0⟩,by dsimp [loss];linarith⟩)
  have hcard : (richAbove 0 m a X (S+U)).card ≤ G.card+H+F.card := by
    have hc := card_le_card hsub
    have h1 := card_union_le (G∪Icc 1 H) F
    have h2 := card_union_le G (Icc 1 H)
    have h3 : (Icc 1 H).card=H := by simp
    omega
  have hloss (n : ℕ) : 0≤loss n := sub_nonneg.2 (Nat.cast_le.2 (card_le_card (new_subset_zero H n)))
  have he : ∑ n∈I,loss n=(previousMass 0 1 0 0 X:ℝ)-previousMass H 1 0 0 X := by
    simp [I,loss,previousMass,sum_sub_distrib,Nat.modEq_one]
  calc
    _ ≤ (F.card:ℝ)*U := by
      apply mul_le_mul_of_nonneg_right _ hU
      have : ((richAbove 0 m a X (S+U)).card:ℝ) ≤ (G.card:ℝ)+H+F.card := by exact_mod_cast hcard
      dsimp [G] at this
      linarith
    _ = ∑ _∈F,U := by simp
    _ ≤ ∑ n∈F,loss n := sum_le_sum fun i hi => (mem_filter.1 hi).2
    _ ≤ ∑ n∈I,loss n := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun n _ _ => hloss n
    _ = _ := he

private theorem normalized_loss :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      ((previousMass 0 1 0 0 X:ℝ)-previousMass H 1 0 0 X)*(log X/X)^2 ≤
        2*(omittedPairBudget 0 1 0 (2*X+2):ℝ)*(log X/X)^2 + C*H/log X := by
  obtain ⟨C,hC,h⟩ := growing_budget averageShiftBound 1 0
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX H
  have h1 := (abs_le.1 (mass_difference_bound H 1 0 0 X (by decide))).1
  have h2 := (abs_le.1 (mass_difference_bound 0 1 0 0 X (by decide))).2
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (log X/X))
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (log X/X))
  linarith only [h3,h4,hX H]

/-- In every progression, a positive proportion of all indices have more than
A X/log²X new prime summands, simultaneously for every history length through
a positive multiple of log X. The constants may depend on A and the progression. -/
theorem critical_history_positive_proportion (m a : ℕ) (hm : 0 < m) (A : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ d : ℝ, 0<d ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (H:ℝ)≤η*log X →
      d*X ≤ (richAbove H m a X (A*X/(log X)^2)).card := by
  let B := max A 0
  have hB : 0 ≤ B := le_max_right ..
  obtain ⟨d,hd,hbase⟩ := positive_proportion 0 m a hm (B+1) (by linarith)
  obtain ⟨C,hC,hbudget⟩ := normalized_loss
  let η := d/(8*C)
  have hη : 0<η := by dsimp [η];positivity
  have hcap : C*η=d/8 := by dsimp [η];field_simp
  have hsmall := (omitted_pair_budget_negligible 0 1 0).eventually_lt_const (by linarith : (0:ℝ)<d/16)
  have hlog := (log_weight_zero.const_mul η).eventually_lt_const (show η*0<d/4 by linarith)
  refine ⟨η,hη,d/2,by positivity,?_⟩
  filter_upwards [hbase,hbudget,hsmall,hlog,eventually_ge_atTop (2:ℕ)] with X hG he hE hH h2
  intro H hηH
  let x : ℝ := X
  let u := x/(log x)^2
  let w := (log x/x)^2
  have hx : 1<x := by dsimp [x];exact_mod_cast (show 1<X by omega)
  have hx0 : 0<x := by linarith
  have hl : 0<log x := log_pos hx
  have hu : 0<u := by dsimp [u];positivity
  have hw : 0<w := by dsimp [w];positivity
  have hidentity : u*w=1/x := by dsimp [u,w];field_simp
  have hCH : C*H/log x ≤ d/8 := by
    rw [←hcap,div_le_iff₀ hl]
    calc
      _ ≤ C*(η*log x) := mul_le_mul_of_nonneg_left hηH hC.le
      _ = _ := by ring
  have hinit : (H:ℝ)/x ≤ d/4 := by
    apply (div_le_div_of_nonneg_right hηH hx0.le).trans
    change η*(log x/x)<d/4 at hH
    simpa [mul_div_assoc] using hH.le
  have hLos : ((previousMass 0 1 0 0 X:ℝ)-previousMass H 1 0 0 X)*w ≤ d/4 := by
    change (omittedPairBudget 0 1 0 (2*X+2):ℝ)*w < d/16 at hE
    change ∀ H : ℕ, _*w≤2*_ *w+C*H/log x at he
    linarith only [hE,he H,hCH]
  have hc := mul_le_mul_of_nonneg_right (count_loss m a X H (B*u) u hu.le) hw.le
  rw [mul_assoc,hidentity,show B*u+u=(B+1)*x/(log x)^2 by dsimp [u];ring] at hc
  have hh := hc.trans hLos
  let V := ((richAbove H m a X (B*u)).card:ℝ)
  have hv : d/2*x≤V := by
    change (((richAbove 0 m a X ((B+1)*x/(log x)^2)).card:ℝ)-V-H)*(1/x)≤d/4 at hh
    rw [←div_eq_mul_one_div,div_le_iff₀ hx0] at hh
    rw [div_le_iff₀ hx0] at hinit
    change d*x≤(richAbove 0 m a X ((B+1)*x/(log x)^2)).card at hG
    linarith
  apply hv.trans
  apply Nat.cast_le.2
  apply card_le_card
  intro n hn
  obtain ⟨h,hn',hep,hp⟩ := mem_filter.1 hn
  refine mem_filter.2 ⟨h,hn',hep,lt_of_le_of_lt ?_ hp⟩
  change A*x/(log x)^2 ≤ B*u
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) hu.le

/-- The critical logarithmic window, with the history length rounded down. -/
theorem floor_log_history_positive_proportion (m a : ℕ) (hm : 0 < m) (A : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ d : ℝ, 0<d ∧ ∀ᶠ X : ℕ in atTop,
      d*X ≤ (richAbove ⌊η*log (X:ℝ)⌋₊ m a X (A*X/(log X)^2)).card := by
  obtain ⟨η,hη,d,hd,h⟩ := critical_history_positive_proportion m a hm A
  refine ⟨η,hη,d,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with X hX hx
  have hlog : 0≤log (X:ℝ) := log_nonneg (by exact_mod_cast hx)
  exact hX _ (Nat.floor_le (by positivity))

end A399669
#print axioms A399669.critical_history_positive_proportion
#print axioms A399669.floor_log_history_positive_proportion
