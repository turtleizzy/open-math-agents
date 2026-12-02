import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Box discrepancy for translated congruence graphs. This controls the elementary
range of the Type I sum. The longer Type I range of HBM Lemma 2.2 requires
cancellation on average beyond this absolute-error estimate. -/
namespace ThreeCubesResearch.HBMTranslatedDiscrepancy
open Finset

def residueCount (a b q v : ℤ) : ℕ := ((Ico a b).filter fun t => t ≡ v [ZMOD q]).card

theorem residue_error {a b q : ℤ} (hab : a≤b) (hq : 0<q) (v : ℤ) :
    |(residueCount a b q v : ℚ)-((b:ℚ)-a)/q| ≤ 1 := by
  let x := ((a:ℚ)-v)/q
  let y := ((b:ℚ)-v)/q
  have pos : (0:ℚ)<q := by exact_mod_cast hq
  have hxy : x≤y := div_le_div_of_nonneg_right (by exact sub_le_sub_right (by exact_mod_cast hab) _) pos.le
  have cnt : (residueCount a b q v : ℤ)=⌈y⌉-⌈x⌉ := by
    rw [residueCount,Int.Ico_filter_modEq_card a b hq v]
    exact max_eq_left (sub_nonneg.2 (Int.ceil_le_ceil hxy))
  have cnt' : (residueCount a b q v : ℚ)=(⌈y⌉:ℚ)-(⌈x⌉:ℚ) := by exact_mod_cast cnt
  have gap : ((b:ℚ)-a)/q=y-x := by dsimp [y,x]; ring
  rw [cnt',gap,abs_le]
  constructor <;> linarith [Int.le_ceil x,Int.le_ceil y,Int.ceil_lt_add_one x,Int.ceil_lt_add_one y]

/-- The residue in each horizontal row may depend arbitrarily on that row. -/
theorem graph_error {a b q : ℤ} (hab : a≤b) (hq : 0<q)
    {ι : Type*} (rows : Finset ι) (v : ι → ℤ) :
    |(∑ y ∈ rows, (residueCount a b q (v y):ℚ))-
      rows.card*(((b:ℚ)-a)/q)| ≤ rows.card := by
  have e : (rows.card:ℚ)*(((b:ℚ)-a)/q)=∑ _y ∈ rows,(((b:ℚ)-a)/q) := by simp
  rw [e,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ =>
    residue_error hab hq (v i))).trans (by simp))

/-- An explicit absolute-discrepancy bound over any finite set of positive moduli.
With at most three cubic root graphs at each prime, this gives the elementary
prime-modulus range below the side of a square box. -/
theorem modulus_average {a b : ℤ} (hab : a≤b) {ι τ : Type*}
    (moduli : Finset ι) (rows : Finset τ) (q : ι → ℤ)
    (hq : ∀ k ∈ moduli, 0<q k) (graphs : ι → Finset ℤ) (R : ℕ)
    (hr : ∀ k ∈ moduli,(graphs k).card≤R) (v : ι → ℤ → τ → ℤ) :
    (∑ k ∈ moduli, |(∑ r ∈ graphs k,∑ y ∈ rows, (residueCount a b (q k) (v k r y) : ℚ))
      -(graphs k).card*rows.card*(((b:ℚ)-a)/(q k))|) ≤ moduli.card*R*rows.card := by
  have each (k : ι) (hk : k∈moduli) :
      |(∑ r ∈ graphs k,∑ y ∈ rows, (residueCount a b (q k) (v k r y) : ℚ))
        -(graphs k).card*rows.card*(((b:ℚ)-a)/(q k))| ≤ R*rows.card := by
    let main := (rows.card:ℚ)*(((b:ℚ)-a)/(q k))
    have e : ((graphs k).card:ℚ)*rows.card*(((b:ℚ)-a)/(q k))=∑ _r ∈ graphs k,main := by
      simp [main,mul_assoc]
    rw [e,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _r ∈ graphs k,(rows.card:ℚ) := Finset.sum_le_sum (fun r _ => graph_error hab (hq k hk) rows (v k r))
      _ = (graphs k).card*(rows.card:ℚ) := by simp
      _ ≤ R*(rows.card:ℚ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr k hk) (by positivity)
  exact (Finset.sum_le_sum each).trans (by simp [mul_assoc])

#print axioms modulus_average
end ThreeCubesResearch.HBMTranslatedDiscrepancy
