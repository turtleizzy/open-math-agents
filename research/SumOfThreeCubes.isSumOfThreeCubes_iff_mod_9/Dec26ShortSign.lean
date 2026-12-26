import Dec26ShortTest
import Mathlib.Topology.Algebra.Order.Field

/-! Reduction of the fixed-level problem to a lower bound for a
signed average. The approximation by quadratic characters and the
analytic bound on the seed class are explicit hypotheses. -/
namespace ThreeCubesResearch.ShortTest
open Filter Topology

variable {n : ℤ} {R : ℕ → Finset Entry} {P : ℕ → Finset ℕ} {δ : ℕ → ℝ}

noncomputable def score (s : Entry) (R : Finset Entry) (P : Finset ℕ) (δ : ℝ) : ℝ :=
  avg 1 R P - δ * avg (value s) R P

theorem expansion (s : Entry) (R : Finset Entry) (P : Finset ℕ) (δ : ℝ) :
    score s R P δ =
      (∑ p ∈ P, (1-δ*(jacobiSym (value s) p:ℝ))*signature 1 R p)/P.card := by
  have twist (p : ℕ) :
      signature (value s) R p = (jacobiSym (value s) p:ℝ) * signature 1 R p := by
    unfold signature
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [jacobiSym.mul_left,one_mul,Int.cast_mul]; ring
  unfold score avg
  rw [← mul_div_assoc, ← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [twist]; ring

structure Estimate (n : ℤ) (s : Entry) (R : ℕ → Finset Entry)
    (P : ℕ → Finset ℕ) (δ : ℕ → ℝ) : Prop where
  validSeed : valid n s
  validRows : ∀ t, ∀ r ∈ R t, valid n r
  complete : ∀ r, valid n r → ∀ᶠ t in atTop, r ∈ R t
  pos : ∀ᶠ t in atTop, 0 < δ t
  vanishes : Tendsto δ atTop (𝓝 0)
  bounded : ∃ B : ℝ, ∀ t, mass (value s) (R t) ≤ B
  approx : ∀ᶠ t in atTop, |score s (R t) (P t) (δ t) -
    (mass 1 (R t)-δ t * mass (value s) (R t))| ≤ (δ t)^2

theorem missing_negative {s : Entry} (h : Estimate n s R P δ)
    (missing : ¬ ∃ x y z : ℤ, x^3+y^3+z^3=n) :
    ∀ᶠ t in atTop, score s (R t) (P t) (δ t) ≤ -(wt s/2)*δ t := by
  have pos := weight_positive h.validSeed
  filter_upwards [h.approx, h.complete s h.validSeed, h.pos,
    h.vanishes.eventually_lt_const (show (0:ℝ)<wt s/2 by positivity)] with t he hs hp hu
  have rel := (abs_le.mp he).2
  rw [no_hit missing (h.validRows t)] at rel
  have lb := mass_lower (h.validRows t) hs (show value s * value s = (value s)^2 by ring)
  nlinarith [mul_le_mul_of_nonneg_left lb hp.le]

theorem represented_positive {s : Entry} (h : Estimate n s R P δ)
    (nc : ¬ ∃ a : ℤ, a^3=n) (rep : ∃ x y z : ℤ, x^3+y^3+z^3=n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, c ≤ score s (R t) (P t) (δ t) := by
  obtain ⟨r,hr,u,hu⟩ := hit nc rep
  have pos := weight_positive hr
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨wt r / 2,by positivity,?_⟩
  have lim : Tendsto (fun t => (δ t)^2 + δ t * B) atTop (𝓝 0) := by
    simpa using (h.vanishes.pow 2).add (h.vanishes.mul_const B)
  filter_upwards [h.approx, h.complete r hr, h.pos,
    lim.eventually_lt_const (show (0:ℝ)<wt r/2 by positivity)] with t he hs hp hl
  have lb := mass_lower (h.validRows t) hs hu
  linarith only [hl, lb, (abs_le.mp he).1, mul_le_mul_of_nonneg_left (hB t) hp.le]

/-- A nonnegative score at arbitrarily large cutoffs suffices. -/
theorem score_iff {s : Entry} (h : Estimate n s R P δ) (nc : ¬ ∃ a : ℤ, a^3=n) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
      ∃ᶠ t in atTop, 0 ≤ score s (R t) (P t) (δ t) := by
  constructor
  · intro rep
    obtain ⟨_,pos,hp⟩ := represented_positive h nc rep
    exact (hp.mono (fun _ p => pos.le.trans p)).frequently
  · intro good
    by_contra miss
    obtain ⟨t,hl,hp,hu⟩ := (good.and_eventually (h.pos.and (missing_negative h miss))).exists
    have hw := weight_positive h.validSeed
    nlinarith

end ThreeCubesResearch.ShortTest
