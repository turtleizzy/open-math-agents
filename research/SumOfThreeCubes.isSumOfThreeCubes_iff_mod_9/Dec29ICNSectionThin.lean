import Dec29ICNSectionMass
import Dec29ICNSectionCRT

/-! Sieved proportions for any target bound. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Filter Finset
open scoped Classical

theorem reciprocal_diverges :
    ¬Summable (fun p : ℕ => if usable p then 1/(p:ℝ) else 0) := by
  intro H
  have hu : IsUnit (4:ZMod 9) := by
    exact isUnit_of_dvd_one ⟨7,by decide⟩
  apply harmonic_diverges _ hu
  apply H.congr_atTop
  filter_upwards [eventually_ge_atTop 100] with p hp
  have ap : (p:ZMod 9)=4 ↔ p%9=4 := by
    rw [show (4:ZMod 9)=((4:ℕ):ZMod 9) by norm_num,ZMod.natCast_eq_natCast_iff']
  simp [harmonic,usable,ap,hp]

theorem large_mass (L : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, usable p) ∧ L < ∑ p ∈ S, 1/(p:ℝ) := by
  by_contra! e
  apply reciprocal_diverges
  refine summable_of_sum_le (c:=L) ?_ ?_
  · intro p
    change 0 ≤ if usable p then 1/(p:ℝ) else 0
    split <;> positivity
  intro T
  rw [← sum_filter]
  exact e (T.filter usable) (fun _ hp => (mem_filter.mp hp).2)

theorem small_product (S : Finset ℕ) (h : ∀ p ∈ S, usable p) :
    (∏ p ∈ S, factor p)*(1+(∑ p ∈ S, 1/(p:ℝ))/144)≤1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hs : ∀ q ∈ S, usable q := fun q hq => h q (mem_insert_of_mem hq)
    have prodnonneg : 0≤∏ q ∈ S, factor q :=
      prod_nonneg (fun q hq => (factor_pos q (hs q hq).2.2).le)
    rw [prod_insert hp,sum_insert hp,mul_assoc,mul_left_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ prodnonneg) (ih hs)
    have a : 1/(144*(p:ℝ))=(1/(p:ℝ))/144 := by rw [div_div,mul_comm (144:ℝ)]
    have b : 0 ≤ ∑ q ∈ S, 1/(q:ℝ) := by positivity
    have c : 0 ≤ 1/(p:ℝ) := by positivity
    unfold factor
    rw [a]
    nlinarith [mul_nonneg b c]

theorem tiny_sift (ε : ℝ) (he : 0<ε) :
    ∃ m : ℕ, 0 < m ∧ Sift m ε := by
  obtain ⟨S,h,l⟩ := large_mass (144/ε)
  let m := ∏ p ∈ S, p^2
  have p0 : 0 < m := prod_pos (fun p hp => pow_pos (h p hp).1.pos _)
  obtain ⟨s,u,b⟩ := sift_many S h
  refine ⟨m,p0,s,u,b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have t := small_product S h
  have mass := (div_lt_iff₀ he).mp l
  have nonneg : 0 ≤ ∑ q ∈ S, 1/(q:ℝ) := by positivity
  refine le_of_mul_le_mul_right (t.trans ?_) (show 0<1+(∑ p ∈ S, 1/(p:ℝ))/144 by positivity)
  linarith

#print axioms large_mass
#print axioms tiny_sift
end ThreeCubesResearch.ICN.Section
