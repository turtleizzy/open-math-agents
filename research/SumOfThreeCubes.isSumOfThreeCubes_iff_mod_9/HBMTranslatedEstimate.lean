import HBMTranslatedBoxes
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Consequences of the quantitative relative-error estimate (1.2) in
Heath-Brown and Moroz (2004). The analytic estimate is an explicit hypothesis. -/
namespace ThreeCubesResearch.HBMTranslatedEstimate
open Filter Topology HBMTranslatedBoxes Asymptotics

noncomputable def mainTerm (c σ X : ℝ) : ℝ :=
  σ*X^2/(3*(Real.log X)^(2*c+1))

theorem main_formula {X : ℝ} (hX : 1<X) (c σ : ℝ) :
    mainTerm c σ X=σ*(eta c X)^2*X^2/(3*Real.log X) := by
  have h := Real.log_pos hX
  unfold mainTerm eta
  rw [Real.rpow_add h,Real.rpow_one,mul_comm 2 c,
      (show (Real.log X)^(c*(2:ℝ))=((Real.log X)^c)^2 from Real.rpow_mul_natCast h.le c 2),
      Real.rpow_neg h.le]
  ring

/-- Equation (1.2), with the positive leading constant kept as a parameter. -/
def RelativeEstimate (P : ℤ → ℤ → ℤ) (c σ : ℝ) : Prop :=
  (fun X : ℝ => ((primeSet P c X).card:ℝ)/mainTerm c σ X-1)
    =O[atTop] (fun X : ℝ => (Real.log (Real.log X))^(-(1/6:ℝ)))

theorem main_grows (c : ℝ) {σ : ℝ} (hσ : 0<σ) : Tendsto (mainTerm c σ) atTop atTop := by
  have bound := (isLittleO_log_rpow_rpow_atTop (2*c+1) (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  have comp : ∀ᶠ X : ℝ in atTop, σ/3*X ≤ mainTerm c σ X := by
    filter_upwards [bound,eventually_gt_atTop (1:ℝ)] with X h hX
    have hr := Real.rpow_pos_of_pos (Real.log_pos hX) (2*c+1)
    have hx : 0<X := by linarith
    simp only [Real.norm_eq_abs,Real.rpow_one,one_mul,abs_of_pos hr,abs_of_pos hx] at h
    unfold mainTerm
    apply (le_div_iff₀ (mul_pos (by norm_num) hr)).2
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hσ.le hx.le)]
  have ht : Tendsto (fun X : ℝ => σ/3*X) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by positivity : 0<σ/3) tendsto_id
  exact tendsto_atTop_mono' _ comp ht

theorem count_grows {P : ℤ → ℤ → ℤ} {c σ : ℝ} (hσ : 0<σ) (e : RelativeEstimate P c σ) :
    Tendsto (fun X => ((primeSet P c X).card : ℝ)) atTop atTop := by
  have tau := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/6 by norm_num)).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have err := e.trans_tendsto tau
  have ratio : Tendsto (fun X => ((primeSet P c X).card:ℝ)/mainTerm c σ X) atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using err.add (tendsto_const_nhds (x:=(1:ℝ)))
  have out := (main_grows c hσ).atTop_mul_pos (by norm_num : (0:ℝ)<1) ratio
  apply out.congr'
  filter_upwards [(main_grows c hσ).eventually_gt_atTop 0] with X hX
  field_simp [hX.ne']

theorem primes_above {P : ℤ → ℤ → ℤ} {c σ : ℝ} (hσ : 0<σ) (e : RelativeEstimate P c σ)
    (B : ℕ) : ∀ᶠ X : ℝ in atTop, ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ B<p ∧
      x∈window c X ∧ y∈window c X ∧ P x y=p := by
  let small := Finset.Icc (0:ℤ) (B:ℤ)
  filter_upwards [(count_grows hσ e).eventually_gt_atTop (small.card:ℝ)] with X hX
  have hcard : small.card < (primeSet P c X).card := by exact_mod_cast hX
  obtain ⟨q,hq,hlarge⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨pos,prime,x,y,hx,hy,he⟩ := mem_primeSet.1 hq
  have ne : (B:ℤ)<q := by
    change q∉Finset.Icc (0:ℤ) (B:ℤ) at hlarge
    contrapose! hlarge
    exact Finset.mem_Icc.2 ⟨pos.le,hlarge⟩
  have eq : (q.natAbs:ℤ)=q := by rw [Int.natCast_natAbs,abs_of_pos pos]
  exact ⟨q.natAbs,x,y,prime,by exact_mod_cast (ne.trans_eq eq.symm),
    mem_window.2 hx,mem_window.2 hy,he.trans eq.symm⟩

#print axioms primes_above
end ThreeCubesResearch.HBMTranslatedEstimate
