import SeparatedPolynomialRoots
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-! Bounded integral values of a separable binary form of degree at least
two put primitive slopes in intervals of radius O(denominator⁻²).
Each dyadic denominator shell has uniformly bounded cardinality. -/
noncomputable section
namespace ThreeCubesResearch.RepeatedPoleSlopes
open Finset Polynomial
open scoped Classical

private theorem separated {q r : ℚ} (diff : q≠r) :
    1 ≤ |(q:ℝ)-r| *((q.den:ℝ)*r.den) := by
  let d := q.num*(r.den:ℤ)-r.num*(q.den:ℤ)
  have dn : d≠0 := by
    intro h
    exact diff (Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h))
  have one : (1:ℤ)≤|d| := by have := abs_pos.mpr dn;omega
  have qn : (q.den:ℝ)≠0 := by exact_mod_cast q.den_pos.ne'
  have rn : (r.den:ℝ)≠0 := by exact_mod_cast r.den_pos.ne'
  have res : ((q:ℝ)-r)*((q.den:ℝ)*r.den)=(d:ℝ) := by
    rw [Rat.cast_def q,Rat.cast_def r]
    dsimp [d]
    push_cast
    field_simp
  rw [←abs_of_nonneg (show 0≤(q.den:ℝ)*r.den by positivity),←abs_mul,res,←Int.cast_abs]
  exact_mod_cast one

/-- Every finite set of fractions in an interval of radius K/Y², with
denominators at most 2Y, has size at most 8K+1. -/
theorem interval {Y K : ℕ} (yp : 0<Y) (a : ℝ) (S : Finset ℚ)
    (bounds : ∀q∈S, q.den≤2*Y ∧ |(q:ℝ)-a| *(Y:ℝ)^2≤K) :
    S.card≤8*K+1 := by
  let bin (q : ℚ) := ⌊4*(Y:ℝ)^2*((q:ℝ)-a)⌋
  let B : ℤ := 4*(K:ℤ)
  have size : (Finset.Icc (-B) B).card=8*K+1 := by simp [B,Int.card_Icc];omega
  rw [←size]
  apply card_le_card_of_injOn bin
  · intro q hq
    obtain ⟨_,small⟩ := bounds q hq
    have ab : |4*(Y:ℝ)^2*((q:ℝ)-a)|≤(B:ℝ) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤4*(Y:ℝ)^2)]
      dsimp [B]
      push_cast
      linarith only [small]
    obtain ⟨lower,upper⟩ := abs_le.mp ab
    apply mem_Icc.mpr
    have left : ((-B:ℤ):ℝ)≤4*(Y:ℝ)^2*((q:ℝ)-a) := by simpa using lower
    exact ⟨Int.le_floor.mpr left,le_trans (Int.floor_mono upper) (by simp)⟩
  · intro q hq r hr equal
    by_contra diff
    have bound := separated diff
    have prod : (q.den:ℝ)*r.den≤4*(Y:ℝ)^2 := calc
      _ ≤ (2*(Y:ℝ))*(2*Y) := mul_le_mul (by exact_mod_cast (bounds q hq).1)
        (by exact_mod_cast (bounds r hr).1) (by positivity) (by positivity)
      _ = _ := by ring
    have apart : 1≤|4*(Y:ℝ)^2*((q:ℝ)-r)| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤4*(Y:ℝ)^2),mul_comm]
      exact bound.trans (mul_le_mul_of_nonneg_left prod (abs_nonneg _))
    let u := 4*(Y:ℝ)^2*((q:ℝ)-a)
    let v := 4*(Y:ℝ)^2*((r:ℝ)-a)
    have e : ⌊u⌋=⌊v⌋ := equal
    have uv : |u-v|<1 := by
      apply abs_lt.mpr
      have a₁ := Int.floor_le u
      have a₂ := Int.lt_floor_add_one u
      rw [e] at a₁ a₂
      constructor <;> linarith only [a₁,a₂,Int.floor_le v,Int.lt_floor_add_one v]
    have same : u-v=4*(Y:ℝ)^2*((q:ℝ)-r) := by dsimp [u,v];ring
    exact apart.not_gt (same ▸ uv)

theorem shell (f : ℂ[X]) (sep : f.Separable) (degree : 0<f.natDegree) (R : ℝ)
    (_rp : 0≤R) : ∃ A : ℕ, ∀ Y : ℕ, 0<Y → ∀ S : Finset ℚ,
    (∀ q∈S, Y≤q.den ∧ q.den≤2*Y ∧ (q.den:ℝ)^2*‖f.eval (q:ℂ)‖≤R) → S.card≤A := by
  obtain ⟨C,cp,near⟩ := SeparatedPolynomialRoots.close_real f sep degree
  obtain ⟨K,cap⟩ := exists_nat_ge (C*R)
  let roots := f.roots.toFinset
  refine ⟨roots.card*(8*K+1),?_⟩
  intro Y yp S values
  let T (a : ℂ) : Finset ℚ := S.filter (fun q : ℚ => |(q:ℝ)-a.re| *(Y:ℝ)^2≤(K:ℝ))
  have unionbound : S⊆roots.biUnion T := by
    intro q hq
    obtain ⟨lo,_,v⟩ := values q hq
    obtain ⟨a,ha,d⟩ := near (q:ℝ)
    rw [Complex.ofReal_ratCast] at d
    refine mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hq,?_⟩⟩
    have power : (Y:ℝ)^2≤(q.den:ℝ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left lo 2
    calc
      _ ≤ C*‖f.eval (q:ℂ)‖*(q.den:ℝ)^2 := mul_le_mul d power (by positivity) (by positivity)
      _ = C*((q.den:ℝ)^2*‖f.eval (q:ℂ)‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left v cp.le).trans cap
  have localbound (a) : (T a).card≤8*K+1 := by
    apply interval yp a.re
    intro q hq
    exact ⟨(values q (mem_filter.mp hq).1).2.1,(mem_filter.mp hq).2⟩
  calc
    S.card ≤ (roots.biUnion T).card := card_le_card unionbound
    _ ≤ ∑a∈roots,(T a).card := card_biUnion_le
    _ ≤ ∑_a∈roots,(8*K+1) := sum_le_sum (fun a _ => localbound a)
    _ = roots.card*(8*K+1) := by simp

theorem logarithmic (f : ℂ[X]) (sep : f.Separable) (degree : 0<f.natDegree) (R : ℝ)
    (rp : 0≤R) : ∃ A : ℕ, ∀ m : ℕ, ∀ S : Finset ℚ,
    (∀ q∈S, q.den<2^m ∧ (q.den:ℝ)^2*‖f.eval (q:ℂ)‖≤R) → S.card≤A*m := by
  obtain ⟨A,est⟩ := shell f sep degree R rp
  refine ⟨A,?_⟩
  intro m
  induction m with
  | zero =>
    intro S vals
    have em : S=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      exact (Nat.not_lt_of_ge q.den_pos) (by simpa using (vals q hq).1))
    simp [em]
  | succ m ih =>
    intro S vals
    let low (q : ℚ) := q.den<2^m
    have hlow : (S.filter low).card≤A*m :=
      ih _ fun q hq => ⟨(mem_filter.mp hq).2,(vals q (mem_filter.mp hq).1).2⟩
    have hhigh : (S.filter (fun q => ¬low q)).card≤A := by
      apply est (2^m) (by positivity)
      intro q hq
      obtain ⟨member,h⟩ := mem_filter.mp hq
      obtain ⟨upper,v⟩ := vals q member
      rw [pow_succ,Nat.mul_comm] at upper
      exact ⟨Nat.le_of_not_gt h,upper.le,v⟩
    have sum := S.card_filter_add_card_filter_not low
    rw [Nat.mul_succ]
    omega

#print axioms logarithmic
end ThreeCubesResearch.RepeatedPoleSlopes
