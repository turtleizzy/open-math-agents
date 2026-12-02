import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

/-! Absolutely convergent primitive-coordinate Euler density. This is the
Möbius coefficient for a single ideal line, before the prime sieve. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedMobiusProduct
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction Finset

def term (q M m : ℕ) : ℝ :=
  if M.Coprime m then (μ m:ℝ)*(Nat.gcd q m:ℝ)/(m:ℝ)^2 else 0

def density (q M : ℕ) : ℝ := ∑' m,term q M m

private theorem one (q M : ℕ) : term q M 1=1 := by simp [term]

private theorem mul (q M : ℕ) {x y : ℕ} (cop : x.Coprime y) :
    term q M (x*y)=term q M x*term q M y := by
  simp only [term,Nat.coprime_mul_iff_right,isMultiplicative_moebius.2 cop,Nat.Coprime.gcd_mul q cop,
    Int.cast_mul,Nat.cast_mul]
  split_ifs <;> first | (exfalso;tauto) | (simp only [mul_pow,mul_zero,zero_mul,div_eq_mul_inv,mul_inv_rev] <;> ring)

/-- Absolute convergence at exponent two is uniform up to the trivial
factor q. For the dyadic average a different uniform gcd estimate applies. -/
theorem abs_summable (M : ℕ) {q : ℕ} (qp : 0<q) : Summable (fun m => ‖term q M m‖) := by
  have series := (Real.summable_one_div_nat_pow.2 (by decide : 1<2)).mul_left (q:ℝ)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ series
  intro m
  dsimp only [term]
  split
  · rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (m:ℝ)),(show |(Nat.gcd q m:ℝ)|=(Nat.gcd q m:ℝ) from abs_of_nonneg (by positivity))]
    have mu : |(μ m:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=m)
    have g : (Nat.gcd q m:ℝ)≤q := by exact_mod_cast Nat.gcd_le_left m qp
    have h := (mul_le_mul mu g (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul (q:ℝ))
    simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right h (sq_nonneg (m:ℝ))
  · simp;positivity

def factor (q M p : ℕ) : ℝ :=
  if p∣M then 1 else if p∣q then 1-1/(p:ℝ) else 1-1/(p:ℝ)^2

private theorem prime_term (q M : ℕ) {p : ℕ} (pp : p.Prime) :
    1+term q M p=factor q M p := by
  simp only [term,factor,moebius_apply_prime pp,Int.cast_neg,Int.cast_one]
  have pc : M.Coprime p ↔ ¬p∣M := Nat.coprime_comm.trans pp.coprime_iff_not_dvd
  by_cases pm : p∣M
  · simp [pm,show ¬M.Coprime p from fun h => pc.1 h pm]
  simp only [if_pos (pc.2 pm),if_neg pm]
  by_cases pq : p∣q
  · have e : Nat.gcd q p=p := Nat.gcd_eq_right pq
    rw [if_pos pq,e]
    have nz : (p:ℝ)≠0 := by exact_mod_cast pp.ne_zero
    field_simp
    ring
  · have e : Nat.gcd q p=1 := ((pp.coprime_iff_not_dvd.2 pq).symm).gcd_eq_one
    rw [if_neg pq,e,Nat.cast_one]
    ring

/-- The primitive coefficient has local factors 1 at p|M, 1−1/p at
p|q not dividing M, and 1−1/p² everywhere else. -/
theorem euler (M : ℕ) {q : ℕ} (qp : 0<q) :
    HasProd (fun p : Nat.Primes => factor q M p.val) (density q M) := by
  have e := EulerProduct.eulerProduct_hasProd (one q M) (fun h => mul q M h) (abs_summable M qp)
    (by simp [term] : term q M 0=0)
  suffices eq : (fun p : Nat.Primes => ∑' j : ℕ,term q M (p.val^j))=fun p : Nat.Primes => factor q M p.val by
    rw [←eq];exact e
  funext p
  have fin : ∑' j : ℕ,term q M (p.val^j)=∑ j ∈ range 2,term q M (p.val^j) := by
    apply tsum_eq_sum
    intro j hj
    have jj : 2≤j := Nat.le_of_not_gt (fun h => hj (mem_range.2 h))
    simp [term,moebius_apply_prime_pow p.property (show j≠0 by omega),show j≠1 by omega]
  rw [fin]
  simpa [sum_range_succ,one] using prime_term q M p.property

theorem density_pos (M : ℕ) {q : ℕ} (qp : 0<q) : 0<density q M := by
  have summ : Summable (fun p : Nat.Primes => term q M p.val) := (abs_summable M qp).of_norm.comp_injective Subtype.val_injective
  have logs := Real.summable_log_one_add_of_summable summ
  have pos (p : Nat.Primes) : 0<1+term q M p.val := by
    rw [prime_term q M p.property]
    have big : (1:ℝ)<p.val := by exact_mod_cast p.property.one_lt
    unfold factor
    split <;> first | positivity | skip
    split
    · exact sub_pos.2 ((div_lt_one (by positivity)).2 big)
    · apply sub_pos.2 ((div_lt_one (by positivity)).2 _)
      nlinarith
  have result := (Real.hasProd_of_hasSum_log pos logs.hasSum)
  have eq : (∏' p : Nat.Primes,(1+term q M p.val))=density q M := by
    simpa only [fun p : Nat.Primes => prime_term q M p.property] using (euler M qp).tprod_eq
  rw [←eq,result.tprod_eq]
  exact Real.exp_pos _

#print axioms euler
#print axioms density_pos
end ThreeCubesResearch.HBMTranslatedMobiusProduct
