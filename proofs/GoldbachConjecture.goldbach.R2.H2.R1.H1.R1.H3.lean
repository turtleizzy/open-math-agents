import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
import Mathlib

/-! The finite main-term step proposed in pull request 140557.
Proof credit: @turtleizzy. The 30-bit coefficient data and each interval bound
are verified in the kernel. Finite proof certificates are elaborated in sequence
to bound working memory during one-file verification. -/


namespace GoldbachFinite

def logIndex (p : ℕ) := (p^16).log2
def scale : ℕ := 160000
def logLo (p : ℕ) := 6931 * logIndex p
def logHi (p : ℕ) := 6932 * (logIndex p+1)

/-- A dyadic interval for the natural logarithm. Both endpoints are computed
with integer arithmetic, using the bit length of the sixteenth power. -/
theorem log_bounds {p : ℕ} (hp : 0<p) :
    (logLo p : ℝ) ≤ scale * Real.log p ∧ scale * Real.log p ≤ (logHi p : ℝ) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hl : (2:ℝ)^logIndex p ≤ (p:ℝ)^16 := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero 16 hp.ne')
  have hu : (p:ℝ)^16 < (2:ℝ)^(logIndex p+1) := by exact_mod_cast (Nat.lt_log2_self (n := p^16))
  have h1 := Real.log_le_log (by positivity) hl
  have h2 := Real.log_lt_log (by positivity) hu
  rw [Real.log_pow, Real.log_pow] at h1 h2
  dsimp [logLo, logHi, scale]
  push_cast at *
  constructor
  · have := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (0.6931:ℝ) ≤ Real.log 2)
      (by positivity : (0:ℝ) ≤ logIndex p)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ (0.6932:ℝ))
      (by positivity : (0:ℝ) ≤ (logIndex p:ℝ)+1)
    nlinarith

end GoldbachFinite


namespace OMA.GoldbachMainTerm
open Finset ArithmeticFunction

lemma gcd_moebius_indicator (d n : ℕ) :
    ∑ e ∈ (d.gcd n).divisors, (moebius e : ℝ) = if Nat.Coprime d n then (1 : ℝ) else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (d.gcd n)) (coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [coe_zeta_mul_apply, intCoe_apply, one_apply, Nat.coprime_iff_gcd_eq_one] using h

lemma sum_coprime_transpose {n : ℕ} (hn : 0<n) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ S.filter (fun d => Nat.Coprime d n), w d =
      ∑ e ∈ n.divisors, (moebius e : ℝ) * ∑ d ∈ S.filter (fun d => e ∣ d), w d := by
  have hset (d : ℕ) : n.divisors.filter (fun e => e ∣ d) = (d.gcd n).divisors := by
    ext e
    simp [Nat.mem_divisors, hn.ne', Nat.dvd_gcd_iff, and_comm]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  calc
    _ = (if d.Coprime n then 1 else 0) * w d := by split <;> simp_all
    _ = _ := by
      rw [← gcd_moebius_indicator, ← hset, sum_mul, sum_filter]
end OMA.GoldbachMainTerm

namespace OMA.GoldbachMainTerm
lemma cutoff_controls_input {n : ℕ} (hn : 0 < n) :
    n^3 < (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1)^8 := by
  let q := Nat.sqrt (Nat.sqrt n)
  let D := Nat.sqrt (n/q)
  change n^3 < (D+1)^8
  have hq : 0<q := by dsimp [q]; exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have hD : n/q < (D+1)^2 := Nat.lt_succ_sqrt' _
  have h : n < (D+1)^2*q := (Nat.div_lt_iff_lt_mul hq).mp hD
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ n := Nat.sqrt_le' _
  have hh : n^3*n < (D+1)^8*n := calc
    _ = n^4 := by ring
    _ < ((D+1)^2*q)^4 := by gcongr
    _ = (D+1)^8*q^4 := by ring
    _ ≤ _ := by gcongr
  exact Nat.lt_of_mul_lt_mul_right hh

lemma finite_cutoff_range {n : ℕ} (hn : 50000 < n) (hn' : n ≤ 1800000000000) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    58 ≤ D ∧ D ≤ 40000 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0<q := by dsimp [q]; exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ n := Nat.sqrt_le' _
  have hq4' : n < (q+1)^4 := by
    calc
      n < (Nat.sqrt n+1)^2 := Nat.lt_succ_sqrt' _
      _ ≤ ((q+1)^2)^2 := by gcongr; exact Nat.lt_succ_sqrt' _
      _ = _ := by ring
  change 58 ≤ Nat.sqrt (n/q) ∧ Nat.sqrt (n/q) ≤ 40000
  constructor
  · rw [Nat.le_sqrt]
    apply (Nat.le_div_iff_mul_le hq).mpr
    by_cases h : 15 ≤ q
    · have h3 : 15^3 ≤ q^3 := by gcongr
      calc
        _ ≤ q^3*q := by gcongr; omega
        _ = q^4 := by ring
        _ ≤ _ := hq4
    · omega
  · apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt']
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    norm_num at ⊢
    by_cases h : 1125 ≤ q
    · omega
    · have hg : q^3 + 4*q^2 + 6*q + 4 ≤ 1124^3 + 4*1124^2 + 6*1124 + 4 := by gcongr <;> omega
      have heq : (q+1)^4=(q^3+4*q^2+6*q+4)*q+1 := by ring
      rw [heq] at hq4'
      calc
        n ≤ (q^3+4*q^2+6*q+4)*q := by omega
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hq
end OMA.GoldbachMainTerm


/-
# Simultaneous lower bounds for packed natural-number coefficients

A carry-free base expansion exposes each lane and each bit of that lane. Adding a
fixed bias in every lane lets one bitwise comparison check a common lower bound.
-/

namespace OMA.GoldbachMainTerm
open Finset

def laneWord (B N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range N, f i * B^i

theorem laneWord_succ (B N : ℕ) (f : ℕ → ℕ) :
    laneWord B (N+1) f = f 0 + B*laneWord B N (fun i => f (i+1)) := by
  rw [laneWord,laneWord,sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Reading a base digit recovers its coefficient when every coefficient fits. -/
theorem laneWord_get {B N : ℕ} {f : ℕ → ℕ} (hB : 0<B) (hf : ∀ i<N, f i<B)
    {i : ℕ} (hi : i<N) : (laneWord B N f / B^i) % B = f i := by
  induction N generalizing i f with
  | zero => omega
  | succ N ih =>
    rw [laneWord_succ]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0,zero_add]
      exact ih (f:=fun i=> f (i+1)) (fun j hj => hf _ (by omega)) (by omega)

/-- Bit `k` of lane `i` is bit `width*i+k` in the packed word. -/
theorem laneWord_testBit {width N : ℕ} {f : ℕ → ℕ} (hf : ∀ i<N, f i<2^width)
    {i k : ℕ} (hi : i<N) (hk : k<width) :
    (laneWord (2^width) N f).testBit (width*i+k) = (f i).testBit k := by
  have h := congrArg (fun z : ℕ => z.testBit k) (laneWord_get (by positivity) hf hi)
  rw [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow] at h
  simpa [hk,Nat.add_comm] using h

theorem laneWord_const (B N c : ℕ) :
    c*laneWord B N (fun _ => 1) = laneWord B N (fun _ => c) := by
  simp [laneWord,mul_sum]

theorem laneWord_add {B N : ℕ} (f g : ℕ → ℕ) :
    laneWord B N f + laneWord B N g = laneWord B N (fun i => f i+g i) := by
  simp [laneWord,add_mul,sum_add_distrib]

/-- Set guard bits after a common lane bias certify the lower bound in every lane. -/
theorem lane_guard (s N T : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i<N, f i<2^s) (hT : T≤2^s)
    (hguard :
      (laneWord (2^(s+1)) N f + (2^s-T)*laneWord (2^(s+1)) N (fun _ => 1)) &&&
        (2^s*laneWord (2^(s+1)) N (fun _ => 1)) =
          2^s*laneWord (2^(s+1)) N (fun _ => 1)) :
    ∀ i<N, T≤f i := by
  rw [laneWord_const,laneWord_const,laneWord_add] at hguard
  intro i hi
  have hH : 2^s<2^(s+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos s; omega
  have hfit (j) (hj : j<N) : f j+(2^s-T)<2^(s+1) := by
    rw [pow_succ]; have := hf j hj; omega
  have hb := congrArg (fun v : ℕ => v.testBit ((s+1)*i+s)) hguard
  rw [Nat.testBit_and, laneWord_testBit hfit hi (by omega),
    laneWord_testBit (f := fun _ => 2^s) (fun _ _ => hH) hi (by omega),
    Nat.testBit_two_pow_self, Bool.and_true] at hb
  by_contra! hlt
  have hbelow : f i+(2^s-T)<2^s := by omega
  rw [Nat.testBit_lt_two_pow hbelow] at hb
  contradiction

end OMA.GoldbachMainTerm



/- One-sided integer coefficients for the catalogue's exact signed short-divisor
main term. A positive coefficient is rounded down, and a negative coefficient
is rounded away from zero. -/
namespace OMA.GoldbachMainTerm
open Finset GoldbachFinite

def gain (d : ℕ) : ℕ :=
  if ArithmeticFunction.moebius d = -1 then logLo d / d.totient else 0

def debit (d : ℕ) : ℕ :=
  if d ≠ 1 ∧ ArithmeticFunction.moebius d = 1 then logHi d / d.totient + 1 else 0

def laneScore (n D : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 D, if d.Coprime n then gain d else debit d

def debitSum (D : ℕ) : ℕ := ∑ d ∈ Icc 1 D, debit d

def mainCut (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

lemma mainCut_constant {j L U q D : ℕ} (hl : L ≤ j) (hu : j ≤ U)
    (hqL : Nat.sqrt (Nat.sqrt (2*L)) = q) (hqU : Nat.sqrt (Nat.sqrt (2*U)) = q)
    (hDL : Nat.sqrt (2*L/q) = D) (hDU : Nat.sqrt (2*U/q) = D) :
    mainCut (2*j) = D := by
  have hL := Nat.mul_le_mul_left 2 hl
  have hU := Nat.mul_le_mul_left 2 hu
  have hq := le_antisymm (hqU ▸ Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hU))
    (hqL ▸ Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hL))
  rw [mainCut,hq]
  exact le_antisymm (hDU ▸ Nat.sqrt_le_sqrt (Nat.div_le_div_right hU))
    (hDL ▸ Nat.sqrt_le_sqrt (Nat.div_le_div_right hL))

lemma signed_weight_lower {d : ℕ} (hd : 0 < d) :
    (gain d : ℝ) - debit d ≤ scale * (-(ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  have hphi : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have h := log_bounds hd
  rcases ArithmeticFunction.moebius_eq_or d with hμ | hμ | hμ
  · simp [gain,debit,hμ]
  · by_cases hd1 : d=1
    · subst d; simp [gain,debit,hμ]
    have hpos : gain d = 0 := by simp [gain,hμ]
    have hneg : debit d = logHi d / d.totient + 1 := by simp [debit,hμ,hd1]
    rw [hpos,hneg,hμ]
    push_cast
    have ht : (logHi d : ℝ) ≤ ((logHi d / d.totient : ℕ)+1:ℝ)*d.totient := by
      exact_mod_cast (by simpa [mul_comm] using
        (Nat.lt_mul_div_succ (logHi d) (Nat.totient_pos.mpr hd)).le :
          logHi d ≤ (logHi d/d.totient + 1)*d.totient)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hphi).mpr
    nlinarith [h.2]
  · simp only [gain,debit,hμ,if_true,Int.reduceNeg,Int.reduceEq,and_false,if_false,
      Nat.cast_zero,sub_zero,Int.cast_neg,Int.cast_one,neg_neg,one_mul]
    have ht : ((logLo d / d.totient : ℕ) : ℝ)*d.totient ≤ logLo d := by
      exact_mod_cast Nat.div_mul_le_self (logLo d) d.totient
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hphi).mpr (ht.trans h.1)

/-- Any strictly positive fixed-point margin proves the original main-term
inequality for this input and cutoff. -/
theorem main_term_from_score {n D : ℕ} (h : scale + debitSum D < laneScore n D) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  have hh : (scale : ℝ) < (laneScore n D : ℝ) - debitSum D := by exact_mod_cast (by omega :
    (scale : ℤ) < (laneScore n D : ℤ) - debitSum D)
  have hsum : (laneScore n D : ℝ) - debitSum D ≤ scale * (-(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient)) := by
    unfold laneScore debitSum
    push_cast
    rw [← sum_sub_distrib, ← sum_neg_distrib, mul_sum, sum_filter]
    apply sum_le_sum
    intro d hd
    split_ifs with hc
    · simpa [hc,neg_div,neg_mul] using signed_weight_lower (mem_Icc.mp hd).1
    · simp
  have hp : (0:ℝ)<scale := by norm_num [scale]
  apply (lt_of_mul_lt_mul_left ?_ hp.le)
  simpa only [mul_one] using hh.trans_le hsum

end OMA.GoldbachMainTerm


/- The packed coprimality mask on a block of even inputs is a slice of a
period-d sequence. The whole word is evaluated via a finite geometric sum. -/
namespace OMA.GoldbachMainTerm
open Finset GoldbachFinite

def coprimeBit (d i : ℕ) : ℕ := if d.Coprime (2*i) then 1 else 0

def coprimeBasis (B d : ℕ) : ℕ := laneWord B d (coprimeBit d)

def ones (B N : ℕ) : ℕ := (B^N-1)/(B-1)

def sliceMask (B L N d : ℕ) : ℕ :=
  let off := L%d
  let k := (off+N)/d+1
  ((coprimeBasis B d * ((B^(d*k)-1)/(B^d-1))) / B^off) % B^N

def scoreCode (B L N D : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 D, (gain d * sliceMask B L N d + debit d * (ones B N - sliceMask B L N d))

def budget (D : ℕ) : ℕ := ∑ d ∈ Icc 1 D, (gain d + debit d)

def mainStatement (n : ℕ) : Prop :=
  (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient)

lemma ones_eq (B N : ℕ) (hB : 1<B) : ones B N = laneWord B N (fun _ => 1) := by
  simp only [laneWord,one_mul,ones]
  exact (Nat.geomSum_eq hB N).symm

lemma word_append (B A N : ℕ) (f : ℕ→ℕ) : laneWord B (A+N) f =
    laneWord B A f + B^A * laneWord B N (fun i => f (A+i)) := by
  simp only [laneWord,sum_range_add,mul_sum,pow_add]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

lemma word_bounded {B N : ℕ} (_hB : 0<B) (f : ℕ→ℕ) (h : ∀ i<N, f i<B) :
    laneWord B N f < B^N := by
  induction N generalizing f with
  | zero => simp [laneWord]
  | succ N ih =>
    rw [laneWord_succ, pow_succ']
    have hx := ih (f:=fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have h1 := Nat.mul_le_mul_left B (show laneWord B N (fun i => f (i+1)) + 1 ≤ B^N by omega)
    have h0 := h 0 (by omega)
    rw [Nat.mul_add_one] at h1
    omega

lemma word_slice {B K A N : ℕ} (hB : 0<B) (f : ℕ→ℕ) (h : ∀ i, f i < B)
    (hK : A+N≤K) : (laneWord B K f / B^A) % B^N = laneWord B N (fun i => f (A+i)) := by
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hK
  rw [show K = A+(N+w) by omega, word_append, Nat.add_mul_div_left _ _ (Nat.pow_pos hB),
    Nat.div_eq_of_lt (word_bounded hB f (fun i _ => h i)), zero_add, word_append,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (word_bounded hB _ (fun i _ => h (A+i)))]

lemma coprimeBit_period (d k i : ℕ) : coprimeBit d (d*k+i) = coprimeBit d i := by
  simp [coprimeBit,show 2*(d*k+i)=(2*k)*d+2*i by ring]

lemma repeated_basis {B d : ℕ} (hB : 1<B) (hd : 0<d) (k : ℕ) :
    laneWord B (d*k) (coprimeBit d) = coprimeBasis B d * ((B^(d*k)-1)/(B^d-1)) := by
  have hpow : 2≤B^d := (Nat.le_self_pow (by omega) B).trans' hB
  rw [pow_mul, ← Nat.geomSum_eq hpow]
  induction k with
  | zero => simp [laneWord]
  | succ k ih =>
    rw [Nat.mul_succ, word_append, sum_range_succ, mul_add, ih]
    simp only [coprimeBit_period,← pow_mul,coprimeBasis]
    ring

lemma sliceMask_eq {B L N d : ℕ} (hB : 1<B) (hd : 0<d) :
    sliceMask B L N d = laneWord B N (fun i => coprimeBit d (L+i)) := by
  let off := L%d
  let k := (off+N)/d+1
  have hK : off+N ≤ d*k := (Nat.lt_mul_div_succ _ hd).le
  have hf (i : ℕ) : coprimeBit d i < B := by unfold coprimeBit; split <;> omega
  change ((coprimeBasis B d * ((B^(d*k)-1)/(B^d-1)))/B^off)%B^N = _
  rw [← repeated_basis hB hd k, word_slice (by omega) _ hf hK]
  apply congrArg (laneWord B N)
  funext i
  have hsum : L+i = d*(L/d)+(off+i) := by have := Nat.mod_add_div L d; dsimp [off]; omega
  rw [hsum,coprimeBit_period]

theorem scoreCode_eq {B L N D : ℕ} (hB : 1<B) :
    scoreCode B L N D = laneWord B N (fun i => laneScore (2*(L+i)) D) := by
  unfold scoreCode
  have hc {d : ℕ} (hd : d ∈ Icc 1 D) :
      ones B N - sliceMask B L N d = laneWord B N (fun i => if d.Coprime (2*(L+i)) then 0 else 1) := by
    have hmask := sliceMask_eq (L:=L) (N:=N) hB (mem_Icc.mp hd).1
    rw [ones_eq _ _ hB,hmask]
    apply Nat.sub_eq_of_eq_add
    rw [laneWord_add]
    apply congrArg (laneWord B N)
    funext i
    unfold coprimeBit
    split_ifs <;> simp
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ i ∈ range N, (if d.Coprime (2*(L+i)) then gain d else debit d)*B^i := by
      apply sum_congr rfl
      intro d hd
      rw [hc hd,sliceMask_eq hB (mem_Icc.mp hd).1,laneWord,laneWord,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold coprimeBit
      split_ifs <;> simp
    _ = _ := by
      rw [sum_comm]
      unfold laneWord laneScore
      apply sum_congr rfl
      intro i _
      rw [sum_mul]

/-- One packed comparison proves the literal Goldbach main term for all even
integers indexed by this constant-cutoff block. -/
theorem main_block (L N q D : ℕ)
    (hqL : Nat.sqrt (Nat.sqrt (2*L)) = q)
    (hqU : Nat.sqrt (Nat.sqrt (2*(L+N-1))) = q)
    (hDL : Nat.sqrt (2*L/q) = D) (hDU : Nat.sqrt (2*(L+N-1)/q) = D)
    (hbudget : budget D < 2^22)
    (hT : 160001+debitSum D ≤ 2^22)
    (hguard : (scoreCode (2^23) L N D + (2^22-(160001+debitSum D))*ones (2^23) N) &&&
      (2^22*ones (2^23) N) = 2^22*ones (2^23) N) :
    ∀ j, L≤j → j<L+N → mainStatement (2*j) := by
  intro j hj hN
  have hcut := mainCut_constant hj (show j ≤ L+N-1 by omega) hqL hqU hDL hDU
  have hf (i : ℕ) (_ : i<N) : laneScore (2*(L+i)) D < 2^22 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) hbudget
    intro d _
    change (if d.Coprime (2*(L+i)) then gain d else debit d) ≤ gain d + debit d
    split <;> omega
  rw [scoreCode_eq (by decide : 1<2^23), ones_eq _ _ (by decide : 1<2^23)] at hguard
  have h := lane_guard 22 N (160001+debitSum D) _ hf hT hguard (j-L) (by omega)
  rw [show L+(j-L)=j by omega] at h
  unfold mainStatement
  rw [hcut]
  apply main_term_from_score
  change 160000+debitSum D < laneScore (2*j) D
  omega

end OMA.GoldbachMainTerm


/- A finite lower bound for the signed short-divisor main term. A common prime
factor charges a positive removed weight in full. A negative removed weight may
be assigned to a single divisor of its index. This turns the contribution of
the large prime factors of an individual input into one scalar bound per prime. -/

namespace OMA.GoldbachMainTerm
open Finset

/-- The selected divisor of a negative term can be arbitrary. -/
def divisorCharge (w : ℤ) (d owner p : ℕ) : ℤ :=
  if 0 ≤ w then (if p ∣ d then w else 0) else (if p = owner then w else 0)

theorem removed_le_charge (Q : Finset ℕ) (w : ℤ) (d owner : ℕ) (hw : owner ∣ d) :
    (if ∃ p ∈ Q, p ∣ d then w else 0) ≤ ∑ p ∈ Q, divisorCharge w d owner p := by
  by_cases h : 0 ≤ w
  · simp only [divisorCharge, if_pos h]
    have hnn (p : ℕ) (_ : p ∈ Q) : 0 ≤ (if p ∣ d then w else 0) := by split <;> omega
    split_ifs with he
    · obtain ⟨p, hp, hpd⟩ := he
      simpa [hpd] using (single_le_sum hnn hp)
    · exact sum_nonneg hnn
  · simp only [divisorCharge, if_neg h, sum_ite_eq']
    by_cases ho : owner ∈ Q
    · have hex : ∃ p ∈ Q, p ∣ d := ⟨owner, ho, hw⟩
      simp [hex, ho]
    · simp only [ho, if_false]
      split <;> omega

theorem sum_kept_lower_bound (I Q : Finset ℕ) (w : ℕ → ℤ) (owner : ℕ → ℕ)
    (hw : ∀ d ∈ I, owner d ∣ d) (M : ℤ) (K : ℕ) (hM : 0 ≤ M) (hK : Q.card ≤ K)
    (hcol : ∀ p ∈ Q, ∑ d ∈ I, divisorCharge (w d) d (owner d) p ≤ M) :
    (∑ d ∈ I, w d) - K * M ≤ ∑ d ∈ I.filter (fun d => ¬ ∃ p ∈ Q, p ∣ d), w d := by
  have hrem : (∑ d ∈ I, if ∃ p ∈ Q, p ∣ d then w d else 0) ≤ (K : ℤ)*M := calc
    _ ≤ ∑ d ∈ I, ∑ p ∈ Q, divisorCharge (w d) d (owner d) p :=
      sum_le_sum (fun d hd => removed_le_charge Q (w d) d (owner d) (hw d hd))
    _ = ∑ p ∈ Q, ∑ d ∈ I, divisorCharge (w d) d (owner d) p := sum_comm
    _ ≤ ∑ _p ∈ Q, M := sum_le_sum hcol
    _ = (Q.card : ℤ)*M := by simp
    _ ≤ (K : ℤ)*M := by gcongr
  rw [sum_filter]
  have eq : (∑ d ∈ I, w d) = (∑ d ∈ I, if ∃ p ∈ Q, p ∣ d then w d else 0)
      + (∑ d ∈ I, if ¬ ∃ p ∈ Q, p ∣ d then w d else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp_all
  omega

/-- Separate the common factors represented by b from the remaining distinct
prime factors of n. -/
theorem coprime_residual {n b d : ℕ} (hn : n ≠ 0) (hb : b ∣ n) :
    d.Coprime n ↔ d.Coprime b ∧
      ¬ ∃ p ∈ n.primeFactors \ b.primeFactors, p ∣ d := by
  constructor
  · intro h
    refine ⟨h.coprime_dvd_right hb, ?_⟩
    rintro ⟨p,hp,hpd⟩
    have hmem := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hmem.1,hpd,hmem.2.1⟩) h
  · rintro ⟨h1,h2⟩
    by_contra hh
    obtain ⟨p,hp,hd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    by_cases hpb : p ∣ b
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hpb⟩) h1
    · exact h2 ⟨p,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩,fun he =>
        hpb (Nat.mem_primeFactors.mp he).2.1⟩,hd⟩

/-- The squarefree small-prime part can be used in the product bound for
the number of unrepresented primes. -/
theorem residual_count_bound {n b t K : ℕ} (hn : 0 < n) (hb : b ∣ n)
    (hs : Squarefree b) (ht : 1 ≤ t)
    (hmin : ∀ p ∈ n.primeFactors \ b.primeFactors, t ≤ p)
    (hmax : n < b*t^(K+1)) : (n.primeFactors \ b.primeFactors).card ≤ K := by
  let Q := n.primeFactors \ b.primeFactors
  have hsub := Nat.primeFactors_mono hb hn.ne'
  have hprod : (∏ p ∈ Q,p) * b = ∏ p ∈ n.primeFactors,p := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact prod_sdiff hsub
  have hpow : t^Q.card ≤ ∏ p ∈ Q,p := by
    simpa using pow_card_le_prod Q (fun p => p) t hmin
  have hle : (∏ p ∈ n.primeFactors,p) ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  by_contra! bad
  change K < Q.card at bad
  have hpow' : t^(K+1) ≤ t^Q.card := Nat.pow_le_pow_right ht (by omega)
  have hh := Nat.mul_le_mul_right b (hpow'.trans hpow)
  rw [hprod, Nat.mul_comm _ b] at hh
  omega

/-- Outside the first six primes the least possible prime factor is 17. -/
theorem residual_ge_seventeen {n : ℕ} (p : ℕ) (hp : p ∈ n.primeFactors \ (n.gcd 30030).primeFactors) :
    17 ≤ p := by
  obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hprime,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp1
  have hnd : ¬p ∣ 30030 := by
    intro hp3
    exact hp2 (Nat.mem_primeFactors.mpr ⟨hprime,Nat.dvd_gcd hdiv hp3,(Nat.gcd_pos_of_pos_right _ (by decide)).ne'⟩)
  by_contra! h
  interval_cases p <;> norm_num at *

/-- If at most one prime lies below the second threshold, charge the first
factor at 17 and all subsequent factors at 19. -/
theorem residual_count_refined {n b K : ℕ} (hn : 0 < n) (hb : b ∣ n) (hs : Squarefree b)
    (hmin : ∀ p ∈ n.primeFactors \ b.primeFactors, 17 ≤ p) (hmax : n < b*17*19^K) :
    (n.primeFactors \ b.primeFactors).card ≤ K := by
  let Q := n.primeFactors \ b.primeFactors
  by_contra! bad
  change K < Q.card at bad
  have hq : Q.Nonempty := card_pos.mp (by omega)
  have h19 (q : ℕ) (hq : q ∈ Q) (hne : q ≠ 17) : 19 ≤ q := by
    have hp := (Nat.mem_primeFactors.mp (mem_sdiff.mp hq).1).1
    have h17 := hmin q hq
    by_contra! h
    have he : q = 18 := by omega
    subst q
    norm_num at hp
  have chosen : ∃ p ∈ Q, ∀ q ∈ Q.erase p, 19 ≤ q := by
    by_cases h17 : 17 ∈ Q
    · exact ⟨17,h17,fun q hq => h19 q (mem_erase.mp hq).2 (mem_erase.mp hq).1⟩
    · obtain ⟨p,hp⟩ := hq
      refine ⟨p,hp,fun q hq' => h19 q (mem_erase.mp hq').2 ?_⟩
      exact fun h => h17 (h ▸ (mem_erase.mp hq').2)
  obtain ⟨p,hp,hrest⟩ := chosen
  have h1 : K ≤ (Q.erase p).card := by rw [card_erase_of_mem hp]; omega
  have hbig : 19^K ≤ ∏ q ∈ Q.erase p,q := (Nat.pow_le_pow_right (by decide : 1 ≤ 19) h1).trans
    (pow_card_le_prod _ _ _ hrest)
  have hall : (∏ q ∈ Q,q)*b = ∏ q ∈ n.primeFactors,q := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact prod_sdiff (Nat.primeFactors_mono hb hn.ne')
  have hsmall : 17*19^K ≤ ∏ q ∈ Q,q := by
    rw [← mul_prod_erase Q (fun q => q) hp]
    exact Nat.mul_le_mul (hmin p hp) hbig
  have hle := Nat.mul_le_mul_right b hsmall
  rw [hall] at hle
  have hlim := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  rw [show b*17*19^K = 17*19^K*b by ring] at hmax
  omega

/-- Fixed-point weight with both signs represented in the integers. -/
def signedCoeff (d : ℕ) : ℤ := (gain d : ℤ) - debit d

/-- A lower coefficient valid throughout the cutoff interval [L,U]. -/
def bandCoeff (L d : ℕ) : ℤ :=
  if d ≤ L then signedCoeff d else min (signedCoeff d) 0

theorem score_difference (n D : ℕ) :
    (laneScore n D : ℤ) - debitSum D = ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n), signedCoeff d := by
  unfold laneScore debitSum signedCoeff
  push_cast
  rw [← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp

theorem band_le_score {n D L U : ℕ} (hL : L ≤ D) (hU : D ≤ U) :
    (∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime n), bandCoeff L d) ≤ (laneScore n D : ℤ) - debitSum D := by
  rw [score_difference]
  have he : ((Icc 1 U).filter fun d => d.Coprime n).filter (· ≤ D) = (Icc 1 D).filter (fun d => d.Coprime n) := by
    ext d
    simp
    omega
  rw [← he]
  conv_rhs => rw [sum_filter]
  apply sum_le_sum
  intro d _
  unfold bandCoeff
  split_ifs <;> first | exact min_le_left .. | exact min_le_right .. | omega

/-- A lower interval total and an upper bound on one prime's charge certify the
literal signed main term throughout the interval. -/
theorem main_term_of_band {n D b L U K : ℕ} (hn : 0 < n) (hb : b ∣ n)
    (hL : L ≤ D) (hU : D ≤ U) (owner : ℕ → ℕ)
    (howner : ∀ d ∈ Icc 1 U, owner d ∣ d)
    (M : ℤ) (hM : 0 ≤ M) (hK : (n.primeFactors \ b.primeFactors).card ≤ K)
    (hcol : ∀ p ∈ n.primeFactors \ b.primeFactors,
      ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b),
        divisorCharge (bandCoeff L d) d (owner d) p ≤ M)
    (hmargin : (GoldbachFinite.scale : ℤ) + K*M <
      ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b), bandCoeff L d) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  have hg := sum_kept_lower_bound ((Icc 1 U).filter fun d => d.Coprime b)
    (n.primeFactors \ b.primeFactors) (bandCoeff L) owner
    (fun d hd => howner d (mem_filter.mp hd).1) M K hM hK hcol
  have he : (((Icc 1 U).filter fun d => d.Coprime b).filter
      fun d => ¬∃ p ∈ n.primeFactors \ b.primeFactors, p ∣ d) =
        (Icc 1 U).filter (fun d => d.Coprime n) := by
    ext d
    simp only [mem_filter, coprime_residual hn.ne' hb, and_assoc]
  rw [he] at hg
  have hle := band_le_score (n:=n) hL hU
  apply main_term_from_score
  omega

theorem sum_over_multiples {U p : ℕ} (hp : 0 < p) (f : ℕ → ℤ)
    (hz : ∀ d ∈ Icc 1 U, ¬ p ∣ d → f d = 0) :
    ∑ d ∈ Icc 1 U, f d = ∑ k ∈ Icc 1 (U / p), f (k*p) := by
  have hfilter : ∑ d ∈ (Icc 1 U).filter (p ∣ ·), f d = ∑ d ∈ Icc 1 U, f d :=
    sum_subset (filter_subset _ _) (by
      intro d hd hh
      exact hz d hd (fun hpd => hh (mem_filter.mpr ⟨hd,hpd⟩)))
  rw [← hfilter]
  apply sum_bij' (fun d _ => d/p) (fun k _ => k*p)
  · intro d hd
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp,Nat.div_le_div_right h2⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) hp,(Nat.le_div_iff_mul_le hp).mp h2⟩,
      dvd_mul_left p k⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro k _
    exact Nat.mul_div_cancel _ hp
  · intro d hd
    rw [Nat.div_mul_cancel (mem_filter.mp hd).2]

def primeColumn (w : ℕ → ℤ) (owner : ℕ → ℕ) (b U p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 (U/p), if (k*p).Coprime b then divisorCharge (w (k*p)) (k*p) (owner (k*p)) p else 0

theorem primeColumn_eq (w : ℕ → ℤ) (owner : ℕ → ℕ) (b U p : ℕ) (hp : 0 < p)
    (ho : ∀ d ∈ Icc 1 U, owner d ∣ d) :
    ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b), divisorCharge (w d) d (owner d) p =
      primeColumn w owner b U p := by
  rw [sum_filter]
  apply sum_over_multiples hp
  intro d hd hpd
  have hne : p ≠ owner d := fun h => hpd (h ▸ ho d hd)
  simp [divisorCharge,hpd,hne]

end OMA.GoldbachMainTerm


/- The possible small-prime masks and cutoff range through one hundred million. -/

namespace OMA.GoldbachMainTerm
open Finset

def smallMasks : Finset ℕ := {2,6,10,14,22,26,30,42,66,70,78,110,130,154,182,210,286,330,390,462,546,770,858,910,1430,2002,2310,2730,4290,6006,10010,30030}

lemma gcd_mem_smallMasks {n : ℕ} (he : Even n) : n.gcd 30030 ∈ smallMasks := by
  have htwo : 2 ∣ n.gcd 30030 := Nat.dvd_gcd (even_iff_two_dvd.mp he) (by decide)
  have hg : n.gcd 30030 ∈ (30030 : ℕ).divisors := by
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n _,by decide⟩
  have hset : (30030 : ℕ).divisors.filter (fun b => 2 ∣ b) = smallMasks := by decide +kernel
  rw [← hset]
  exact mem_filter.mpr ⟨hg,htwo⟩

lemma cutoff_hundred_million {n : ℕ} (hn : 50000 < n) (hN : n ≤ 100000000) :
    58 ≤ mainCut n ∧ mainCut n ≤ 1006 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0 < q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ _ := Nat.sqrt_le' _
  have hq4' : n < (q+1)^4 := by
    calc
      n < (Nat.sqrt n+1)^2 := Nat.lt_succ_sqrt' _
      _ ≤ ((q+1)^2)^2 := by gcongr; exact Nat.lt_succ_sqrt' _
      _ = _ := by ring
  change 58 ≤ Nat.sqrt (n/q) ∧ Nat.sqrt (n/q) ≤ 1006
  constructor
  · exact (finite_cutoff_range hn (by omega)).1
  · apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt']
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    norm_num at ⊢
    by_cases h : 99 ≤ q
    · omega
    · have h3 : q^3+4*q^2+6*q+4 ≤ 98^3+4*98^2+6*98+4 := by gcongr <;> omega
      have heq : (q+1)^4 = (q^3+4*q^2+6*q+4)*q+1 := by ring
      rw [heq] at hq4'
      calc
        n ≤ (q^3+4*q^2+6*q+4)*q := by omega
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hq

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def packedRows : ℕ := 0xfba685e0869e49c7da71000229b15053a7df70029dbe800a710004a9c400f9a684cfca9d54829a710018e9ae1c23a7b3f2969a9bc0fa7100fbe9d56400a710002e9b13c09a710005e9e33008a7a9b18a9ade414a7100fae9d588f5a68280da9c40000a71000b29b06c51a7e33fa29d5881ea71000029c400f3a68241169af3000a7100f969d5a030a7c230229e1b400a7100f8e9d5b40ba60b11829ad9078a71000d69c40012a7ae603e9c40000a71001129aee4efa67fe03a9e28c77a710017e9ad541aa7100f729d5f808a710027a9a8c009a71000929b01027a7100f669d61415a7b2f0029c4001da710002e9b06c4ea7eb5f5a9d63017a71002729a89021a7bbbf529d62800a71000229de90e9a67d126e9a86474a71000269c4000fa5f2cf429d6500ea71000ce9c400e7a67bd04a9c40000a710008e9afa0e6a67b32669a8080ba7100f2e9d68408a71001069ae0c72a710007a9e76ce4a679e0a69af2009a7100f1e9d6ac00a62250ca9c40071a7100f169d6c44ba7f2b16a9ac3838a71000569e5bc14a7ba00229af6c00a710003a9afc0e0a678202e9e3fc00a71001669ac1c4aa7f440269af746fa71000029c4002ca7cff0fe9ad8012a7100eee9d710dda67610769e86808a7100ee69d72400a7100ee29d73000a710024a9a6e0dba674beda9d74824a71000029c40009a7baa0c29c40036a71000869ae840ea5e0509e9ae300fa71000229c400d8a672815a9ab4800a7100ebe9d798d7a671d0529e6f815a7100eb69d79000a5f66eb29d79c35a71000269c4001ea7ca8eaa9d7b023a710002e9aea808a71002369a6081aa71000029c40017a71000029c40069a71002329a5d0d2a66f103a9c40000a7100e8e9d804d1a66e403e9c40009a710014e9aa8c45a80340229c40000a710022a9a56029a7dcbe7a9d8440ba7100e769d8501da7d0f0029c40033a7100e6e9d84844a8054e6a9d85414a71000029c400cca66b60269adc808a71001469aa1412a7c9421e9a4e80ea7100e569d89400a7100e529d8a432a710021a9a4ac0fa7c9402e9e39421a71000929acacc8a66810b29c40000a71000229ad3009a5d91e3a9d8f063a710006a9ec14c6a666607a9acac00a71000e29ab0427a7e5d20e9a42862a7100e269d91441a80ee13a9a94400a710003a9c40008a7cc408e9ac2800a71000269acd4c2a664004a9ea5830a710003e9c40015a7100e0a9d97460a71002029a36800a5f9fe029d99000a71000769ac08bfa66150229c4005fa71000da9aa403fa8170df29d9cc09a710002e9e9a8bda65f7dea9d9e800a710012e9a8600ea7d3f1f69a2d817a7100dde9d9f000a71000d69a9f008a71000a69c400baa65dc12a9a8000fa7100dce9da2c1aa7e300269ea1812a7100dc69da4c14a71000869aae40ba71000029c400b7a65aedba9da7c1ea71000229ab5424a7f4a0029c40000a7100dae9daac00a710003a9c4005aa71001e29a1b009a71000ce9a91800a7100d9e9dac4b3a65801de9a16859a71000029e61008a5b9002e9ab0c2ca710009e9c40023a7f99d8a9db181da71000ca9a88cb0a654e05e9f06c00a71000269aa9400a7100d7a9db5c00a71001d29a084aea652c0229aa440ea71001169a62cada651a0029c40056a7100d669db880ba59c406a9a9c815a71001ca9a02000a71001129a5ec09a7100d569dbd00fa7e891c699fd008a71000c29a79838a8321d4a9dc0400a71000029c400a8a64d4d429dc2c00a710007a9a8bc21a80621be99f2853a710002e9a97012a71000269e99829a71000229ee04a5a64b1d2a9dc7000a7100d269dc8417a7f9d0929c40014a71001069a4c036a83add1a9dcbc51a710003e9f0d000a71000769a7fc00a7100d0e9dcf808a7f010569f4040ba7100d069dd2035a8407d029dd3400a710008e9c4000ea7f680029c4001aa71000fe9a3f89ea643b1a699d9027a7100cee9dd7000a71000229a7f84ea71000269f0849ca64110029c40000a71000b29a56c9ba63fc02e9c4000fa7100cd69ddec33a84a4cd29de0400a71000529f61499a63d0cca9de3008a710005e9a6c01ea81b203a9f3b009a7100cbe9de4432a84e60029c4004ba71000869c40015a80cbcb29de8800a7100cae9de9c0ba801318e99b844aa71000229ed7400a7100ca29dee412a710018a99b181da82270269a65000a7100c969df2892a63460029c40024a710006a9a56030a85960a69a3a00ea710018299a8808a7100c829df7000a710002e9c40014a817817e99a1800a7100c769dfbc09a555bc729dfd423a71000029c4008da62e20e29a07417a7100c669e0208ca62c80229f56800a71000569a4680fa7100c5a9e03c45a710004a9fa848aa62ad09e9a2340ba71000269a49c00a710007a9c40044a7100c469e0c000a558b0da99f6408a710016a9981087a625bc3a9e11400a71000029c40086a623f1669979421a71000d699eb42ca87260529a34409a71000769c4001aa83be02e9c40000a71000229a34483a62030029c40041a7100c169e1e00ea7100c129e1fc00a710015a9965812a830c05e9a1d815a71000ce99d8080a61a90269c40000a710009299fe408a5289bfa9e27c3fa71000029c4000ba82990ca99d0000a7100bee9e2d87da616714e9950400a7100be69e31829a889b08e99edc0fa71000029c40009a82ec0229a12c14a7100bd69e39800a7100146994301ea7100bce9e3a400a71000c299ba800a710002e9fe4078a60dd04a9a02400a7100bbe9e42c77a60ba06a9c40008a71000269c40027a89a405699f1c1da710013a9925817a85e408699d2800a7100ba69e4c474a606d03ea039c0ea7100b9e9e50c00a50f5b9a9e5300ba71000229c40072a6022b929e57c09a71000029f90471a5ffc12e990b838a710005299d8c00a7100b829e5d400a710012a990646fa5fcd0b29989c12a7100b769e64c08a84bd0029c40000a7100b6e9e69c24a8b5202699d6c36a710003aa07ac0fa860eb629e71800a7100b5e9e74015a8766002a02b835a710007a999e023a8be10229c4001aa710005e9c40069a5ef2b4a9e7d400a7100b469e80009a85e811698d0c00a71000a6995c40ba71000769986c33a710011298ca414a8859b329e8a008a710004a99a2c0ea873d0029c40032a710003e99a2c21a8d4eb229e95c00a7100026a093063a5dfdb1a9e9bc00a710009e993bc62a5def10698a8000a71000229998800a4a13b0a9ea3c30a71000569c40060a5d89002a01d000a7100afe9ead45fa5d550fe988ac09a7100af69eb4000a710003a997d417a71000029c40008a8803aea9eb940fa710006a9947012a8a910529c4000ba7100ade9ec3c1ea8faf0929907800a71000029c4005aa5c8a0269c40000a7100ace9ecd459a5c4f022a10242ca710008e98f641da9082ac29ed8800a71000029c40000a7100aba9ee000ea7100ab69ee4056a5bbf02ea167415a71000029c40009a710003e9934008a71000e2982b800a7100aa29ef3000a710008698c9c53a5afa04a9c40029a7100a969efa400a43a405e98f6814a71000da980cc51a5a9a0029c40000a7100022991980ba8c470d697f8800a710003a990281aa939fa7a9f13c27a71000029c4004ea59eaa729f1d000a7100a6e9f21c0fa8ec80ce97d6000a7100a669f2b408a710007a987f809a71000ca97c804ba592b05698b4000a710002e98dd44aa58d90029c40012a71000769865c00a7100a4a9f49424a71000c297a180ea906c0229c40000a7100052988e000a8e54026a25c423a7100a369f5ec17a9741a329f64400a710003e9c40045a577da2a9f69c0ba71000029c40044a571d002a250408a7100a1e9f7bc00a7100a1a9f82021a71000b29749c09a911606a980d000a7100a0e9f8e841a562103a9c40000a710004a9835015a9a41a029fa2400a7100022a2f703fa557d02e984f800a71009f69fb0000a71000a696f740fa7100026983d014a9bfa0029c4001ea71000029c40000a71009e29fcd800a71009de9fd5408a948809e96bd01da710005e9793c00a71009d29fe580ea7100002a34cc0ba97759ca9ff5c09a71009c69ffe438a52890029c40000a71009bea007c12a9fa002297d7800a7100092965f836a51a803e978c800a71000569740c35a515208e964101aa71009a6a036c00a2b0c0269796000a710002e9c40033a5058052970bc08a710003a974b032a4fb108695f1000a710098ea06b800a710098aa06d800a7100002a4c7c30a4e96982a083c00a710097ea08f409a9e7f0029c40017a7100022972140faa72604a968fc0ba710007a956c800a9e1f96aa0b9800a7100966a0c642ca4c13076953f000a71000029c4000eaaa8895aa0e4815a71000269c40008aa2eb0029c40000a710094ea10f829a49b4002a626014a7100946a123400a710002e9632c00a710006a9491827a486193aa148400a710003e95a6400aa5570229c40009a710092ea170400a710092aa182412a71000029c40024a455f03a954c800a710000295c3023a448305e93c9800a7100916a1cac0bab688912a1df808a71000029c40021a423a026952ac00a7100906a214c00ab02c0569324800a71008fea236400a71000029c4000fa710005292c5c1ea3ee70029c40000a7100022946c01da3d2d0029c4000ea710002e93c9809ac2f98e2a2d6400a710004a9200400aba198daa304c00a71008d6a31501aa38c2002ab56800a71008cea348808acaae8caa36c800a71000029c40000a71008c2a3a7000a71000269248817a333003e906700ba71000029260800a71008b2a42c000a710003a8fad815a2e98022915ac00a71008a6a4ab414a2bf30029c40000a710089ea4ed400ae1cf00290dac09a71000029c40012a25c8892a58e800a710088ea5b9c00adf8d02e8d2c008a7100886a632800af2f40028e91c00a71000029c4000fa1a5987aa6da800a7100876a73840ea16180268a92c00a71000028c82c00a710086aa818400a710002288ffc00a71000029c40000a710085ea932c0ba03740029c40000a7100856aa1c000b3308852aaa2000a710000284464099f2a284aabdac00a710000284d68089e63900280d5400a710083eae12c00b78f983aaedd000a71000029c400009c5810029c40000a710082eb266c009ae090027432400a7100826b571800a7100822b7bf400a710000266f080095db4802bd87400a7100802c17a000903710029c40000a7100802cde2c008385b802dadbc00a7100802f0db600c22300029c40000a7100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def patternRow (d : ℕ) : ℤ × ℕ × Bool :=
  let lane := packedRows >>> (30*d)
  ((lane % 524288 : ℕ) - (160000:ℤ),(lane >>> 19) % 1024,lane.testBit 29)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def PatternRowOK (d : ℕ) : Prop := (patternRow d).1 = signedCoeff d ∧
    (patternRow d).2.1 ∣ d ∧ (patternRow d).2.2 = decide d.Prime

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
instance (d : ℕ) : Decidable (PatternRowOK d) := by unfold PatternRowOK; infer_instance

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row0 : PLift (PatternRowOK 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1 : PLift (PatternRowOK 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row2 : PLift (PatternRowOK 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row3 : PLift (PatternRowOK 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row4 : PLift (PatternRowOK 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row5 : PLift (PatternRowOK 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row6 : PLift (PatternRowOK 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row7 : PLift (PatternRowOK 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row8 : PLift (PatternRowOK 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row9 : PLift (PatternRowOK 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row10 : PLift (PatternRowOK 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row11 : PLift (PatternRowOK 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row12 : PLift (PatternRowOK 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row13 : PLift (PatternRowOK 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row14 : PLift (PatternRowOK 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row15 : PLift (PatternRowOK 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row16 : PLift (PatternRowOK 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row17 : PLift (PatternRowOK 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row18 : PLift (PatternRowOK 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row19 : PLift (PatternRowOK 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row20 : PLift (PatternRowOK 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row21 : PLift (PatternRowOK 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row22 : PLift (PatternRowOK 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row23 : PLift (PatternRowOK 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row24 : PLift (PatternRowOK 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row25 : PLift (PatternRowOK 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row26 : PLift (PatternRowOK 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row27 : PLift (PatternRowOK 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row28 : PLift (PatternRowOK 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row29 : PLift (PatternRowOK 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row30 : PLift (PatternRowOK 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row31 : PLift (PatternRowOK 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row32 : PLift (PatternRowOK 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row33 : PLift (PatternRowOK 33) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row34 : PLift (PatternRowOK 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row35 : PLift (PatternRowOK 35) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row36 : PLift (PatternRowOK 36) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row37 : PLift (PatternRowOK 37) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row38 : PLift (PatternRowOK 38) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row39 : PLift (PatternRowOK 39) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row40 : PLift (PatternRowOK 40) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row41 : PLift (PatternRowOK 41) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row42 : PLift (PatternRowOK 42) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row43 : PLift (PatternRowOK 43) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row44 : PLift (PatternRowOK 44) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row45 : PLift (PatternRowOK 45) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row46 : PLift (PatternRowOK 46) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row47 : PLift (PatternRowOK 47) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row48 : PLift (PatternRowOK 48) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row49 : PLift (PatternRowOK 49) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row50 : PLift (PatternRowOK 50) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row51 : PLift (PatternRowOK 51) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row52 : PLift (PatternRowOK 52) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row53 : PLift (PatternRowOK 53) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row54 : PLift (PatternRowOK 54) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row55 : PLift (PatternRowOK 55) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row56 : PLift (PatternRowOK 56) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row57 : PLift (PatternRowOK 57) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row58 : PLift (PatternRowOK 58) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row59 : PLift (PatternRowOK 59) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row60 : PLift (PatternRowOK 60) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row61 : PLift (PatternRowOK 61) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row62 : PLift (PatternRowOK 62) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row63 : PLift (PatternRowOK 63) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows00 {d : ℕ} (hL : 0 ≤ d) (hU : d ≤ 63) : PatternRowOK d := by
  interval_cases d
  · exact row0.down
  · exact row1.down
  · exact row2.down
  · exact row3.down
  · exact row4.down
  · exact row5.down
  · exact row6.down
  · exact row7.down
  · exact row8.down
  · exact row9.down
  · exact row10.down
  · exact row11.down
  · exact row12.down
  · exact row13.down
  · exact row14.down
  · exact row15.down
  · exact row16.down
  · exact row17.down
  · exact row18.down
  · exact row19.down
  · exact row20.down
  · exact row21.down
  · exact row22.down
  · exact row23.down
  · exact row24.down
  · exact row25.down
  · exact row26.down
  · exact row27.down
  · exact row28.down
  · exact row29.down
  · exact row30.down
  · exact row31.down
  · exact row32.down
  · exact row33.down
  · exact row34.down
  · exact row35.down
  · exact row36.down
  · exact row37.down
  · exact row38.down
  · exact row39.down
  · exact row40.down
  · exact row41.down
  · exact row42.down
  · exact row43.down
  · exact row44.down
  · exact row45.down
  · exact row46.down
  · exact row47.down
  · exact row48.down
  · exact row49.down
  · exact row50.down
  · exact row51.down
  · exact row52.down
  · exact row53.down
  · exact row54.down
  · exact row55.down
  · exact row56.down
  · exact row57.down
  · exact row58.down
  · exact row59.down
  · exact row60.down
  · exact row61.down
  · exact row62.down
  · exact row63.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row64 : PLift (PatternRowOK 64) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row65 : PLift (PatternRowOK 65) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row66 : PLift (PatternRowOK 66) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row67 : PLift (PatternRowOK 67) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row68 : PLift (PatternRowOK 68) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row69 : PLift (PatternRowOK 69) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row70 : PLift (PatternRowOK 70) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row71 : PLift (PatternRowOK 71) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row72 : PLift (PatternRowOK 72) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row73 : PLift (PatternRowOK 73) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row74 : PLift (PatternRowOK 74) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row75 : PLift (PatternRowOK 75) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row76 : PLift (PatternRowOK 76) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row77 : PLift (PatternRowOK 77) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row78 : PLift (PatternRowOK 78) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row79 : PLift (PatternRowOK 79) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row80 : PLift (PatternRowOK 80) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row81 : PLift (PatternRowOK 81) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row82 : PLift (PatternRowOK 82) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row83 : PLift (PatternRowOK 83) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row84 : PLift (PatternRowOK 84) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row85 : PLift (PatternRowOK 85) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row86 : PLift (PatternRowOK 86) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row87 : PLift (PatternRowOK 87) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row88 : PLift (PatternRowOK 88) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row89 : PLift (PatternRowOK 89) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row90 : PLift (PatternRowOK 90) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row91 : PLift (PatternRowOK 91) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row92 : PLift (PatternRowOK 92) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row93 : PLift (PatternRowOK 93) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row94 : PLift (PatternRowOK 94) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row95 : PLift (PatternRowOK 95) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row96 : PLift (PatternRowOK 96) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row97 : PLift (PatternRowOK 97) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row98 : PLift (PatternRowOK 98) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row99 : PLift (PatternRowOK 99) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row100 : PLift (PatternRowOK 100) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row101 : PLift (PatternRowOK 101) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row102 : PLift (PatternRowOK 102) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row103 : PLift (PatternRowOK 103) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row104 : PLift (PatternRowOK 104) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row105 : PLift (PatternRowOK 105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row106 : PLift (PatternRowOK 106) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row107 : PLift (PatternRowOK 107) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row108 : PLift (PatternRowOK 108) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row109 : PLift (PatternRowOK 109) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row110 : PLift (PatternRowOK 110) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row111 : PLift (PatternRowOK 111) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row112 : PLift (PatternRowOK 112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row113 : PLift (PatternRowOK 113) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row114 : PLift (PatternRowOK 114) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row115 : PLift (PatternRowOK 115) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row116 : PLift (PatternRowOK 116) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row117 : PLift (PatternRowOK 117) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row118 : PLift (PatternRowOK 118) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row119 : PLift (PatternRowOK 119) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row120 : PLift (PatternRowOK 120) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row121 : PLift (PatternRowOK 121) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row122 : PLift (PatternRowOK 122) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row123 : PLift (PatternRowOK 123) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row124 : PLift (PatternRowOK 124) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row125 : PLift (PatternRowOK 125) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row126 : PLift (PatternRowOK 126) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row127 : PLift (PatternRowOK 127) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows01 {d : ℕ} (hL : 64 ≤ d) (hU : d ≤ 127) : PatternRowOK d := by
  interval_cases d
  · exact row64.down
  · exact row65.down
  · exact row66.down
  · exact row67.down
  · exact row68.down
  · exact row69.down
  · exact row70.down
  · exact row71.down
  · exact row72.down
  · exact row73.down
  · exact row74.down
  · exact row75.down
  · exact row76.down
  · exact row77.down
  · exact row78.down
  · exact row79.down
  · exact row80.down
  · exact row81.down
  · exact row82.down
  · exact row83.down
  · exact row84.down
  · exact row85.down
  · exact row86.down
  · exact row87.down
  · exact row88.down
  · exact row89.down
  · exact row90.down
  · exact row91.down
  · exact row92.down
  · exact row93.down
  · exact row94.down
  · exact row95.down
  · exact row96.down
  · exact row97.down
  · exact row98.down
  · exact row99.down
  · exact row100.down
  · exact row101.down
  · exact row102.down
  · exact row103.down
  · exact row104.down
  · exact row105.down
  · exact row106.down
  · exact row107.down
  · exact row108.down
  · exact row109.down
  · exact row110.down
  · exact row111.down
  · exact row112.down
  · exact row113.down
  · exact row114.down
  · exact row115.down
  · exact row116.down
  · exact row117.down
  · exact row118.down
  · exact row119.down
  · exact row120.down
  · exact row121.down
  · exact row122.down
  · exact row123.down
  · exact row124.down
  · exact row125.down
  · exact row126.down
  · exact row127.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row128 : PLift (PatternRowOK 128) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row129 : PLift (PatternRowOK 129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row130 : PLift (PatternRowOK 130) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row131 : PLift (PatternRowOK 131) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row132 : PLift (PatternRowOK 132) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row133 : PLift (PatternRowOK 133) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row134 : PLift (PatternRowOK 134) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row135 : PLift (PatternRowOK 135) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row136 : PLift (PatternRowOK 136) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row137 : PLift (PatternRowOK 137) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row138 : PLift (PatternRowOK 138) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row139 : PLift (PatternRowOK 139) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row140 : PLift (PatternRowOK 140) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row141 : PLift (PatternRowOK 141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row142 : PLift (PatternRowOK 142) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row143 : PLift (PatternRowOK 143) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row144 : PLift (PatternRowOK 144) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row145 : PLift (PatternRowOK 145) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row146 : PLift (PatternRowOK 146) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row147 : PLift (PatternRowOK 147) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row148 : PLift (PatternRowOK 148) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row149 : PLift (PatternRowOK 149) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row150 : PLift (PatternRowOK 150) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row151 : PLift (PatternRowOK 151) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row152 : PLift (PatternRowOK 152) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row153 : PLift (PatternRowOK 153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row154 : PLift (PatternRowOK 154) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row155 : PLift (PatternRowOK 155) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row156 : PLift (PatternRowOK 156) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row157 : PLift (PatternRowOK 157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row158 : PLift (PatternRowOK 158) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row159 : PLift (PatternRowOK 159) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row160 : PLift (PatternRowOK 160) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row161 : PLift (PatternRowOK 161) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row162 : PLift (PatternRowOK 162) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row163 : PLift (PatternRowOK 163) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row164 : PLift (PatternRowOK 164) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row165 : PLift (PatternRowOK 165) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row166 : PLift (PatternRowOK 166) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row167 : PLift (PatternRowOK 167) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row168 : PLift (PatternRowOK 168) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row169 : PLift (PatternRowOK 169) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row170 : PLift (PatternRowOK 170) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row171 : PLift (PatternRowOK 171) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row172 : PLift (PatternRowOK 172) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row173 : PLift (PatternRowOK 173) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row174 : PLift (PatternRowOK 174) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row175 : PLift (PatternRowOK 175) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row176 : PLift (PatternRowOK 176) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row177 : PLift (PatternRowOK 177) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row178 : PLift (PatternRowOK 178) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row179 : PLift (PatternRowOK 179) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row180 : PLift (PatternRowOK 180) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row181 : PLift (PatternRowOK 181) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row182 : PLift (PatternRowOK 182) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row183 : PLift (PatternRowOK 183) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row184 : PLift (PatternRowOK 184) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row185 : PLift (PatternRowOK 185) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row186 : PLift (PatternRowOK 186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row187 : PLift (PatternRowOK 187) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row188 : PLift (PatternRowOK 188) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row189 : PLift (PatternRowOK 189) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row190 : PLift (PatternRowOK 190) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row191 : PLift (PatternRowOK 191) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows02 {d : ℕ} (hL : 128 ≤ d) (hU : d ≤ 191) : PatternRowOK d := by
  interval_cases d
  · exact row128.down
  · exact row129.down
  · exact row130.down
  · exact row131.down
  · exact row132.down
  · exact row133.down
  · exact row134.down
  · exact row135.down
  · exact row136.down
  · exact row137.down
  · exact row138.down
  · exact row139.down
  · exact row140.down
  · exact row141.down
  · exact row142.down
  · exact row143.down
  · exact row144.down
  · exact row145.down
  · exact row146.down
  · exact row147.down
  · exact row148.down
  · exact row149.down
  · exact row150.down
  · exact row151.down
  · exact row152.down
  · exact row153.down
  · exact row154.down
  · exact row155.down
  · exact row156.down
  · exact row157.down
  · exact row158.down
  · exact row159.down
  · exact row160.down
  · exact row161.down
  · exact row162.down
  · exact row163.down
  · exact row164.down
  · exact row165.down
  · exact row166.down
  · exact row167.down
  · exact row168.down
  · exact row169.down
  · exact row170.down
  · exact row171.down
  · exact row172.down
  · exact row173.down
  · exact row174.down
  · exact row175.down
  · exact row176.down
  · exact row177.down
  · exact row178.down
  · exact row179.down
  · exact row180.down
  · exact row181.down
  · exact row182.down
  · exact row183.down
  · exact row184.down
  · exact row185.down
  · exact row186.down
  · exact row187.down
  · exact row188.down
  · exact row189.down
  · exact row190.down
  · exact row191.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row192 : PLift (PatternRowOK 192) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row193 : PLift (PatternRowOK 193) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row194 : PLift (PatternRowOK 194) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row195 : PLift (PatternRowOK 195) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row196 : PLift (PatternRowOK 196) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row197 : PLift (PatternRowOK 197) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row198 : PLift (PatternRowOK 198) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row199 : PLift (PatternRowOK 199) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row200 : PLift (PatternRowOK 200) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row201 : PLift (PatternRowOK 201) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row202 : PLift (PatternRowOK 202) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row203 : PLift (PatternRowOK 203) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row204 : PLift (PatternRowOK 204) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row205 : PLift (PatternRowOK 205) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row206 : PLift (PatternRowOK 206) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row207 : PLift (PatternRowOK 207) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row208 : PLift (PatternRowOK 208) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row209 : PLift (PatternRowOK 209) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row210 : PLift (PatternRowOK 210) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row211 : PLift (PatternRowOK 211) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row212 : PLift (PatternRowOK 212) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row213 : PLift (PatternRowOK 213) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row214 : PLift (PatternRowOK 214) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row215 : PLift (PatternRowOK 215) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row216 : PLift (PatternRowOK 216) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row217 : PLift (PatternRowOK 217) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row218 : PLift (PatternRowOK 218) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row219 : PLift (PatternRowOK 219) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row220 : PLift (PatternRowOK 220) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row221 : PLift (PatternRowOK 221) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row222 : PLift (PatternRowOK 222) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row223 : PLift (PatternRowOK 223) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row224 : PLift (PatternRowOK 224) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row225 : PLift (PatternRowOK 225) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row226 : PLift (PatternRowOK 226) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row227 : PLift (PatternRowOK 227) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row228 : PLift (PatternRowOK 228) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row229 : PLift (PatternRowOK 229) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row230 : PLift (PatternRowOK 230) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row231 : PLift (PatternRowOK 231) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row232 : PLift (PatternRowOK 232) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row233 : PLift (PatternRowOK 233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row234 : PLift (PatternRowOK 234) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row235 : PLift (PatternRowOK 235) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row236 : PLift (PatternRowOK 236) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row237 : PLift (PatternRowOK 237) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row238 : PLift (PatternRowOK 238) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row239 : PLift (PatternRowOK 239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row240 : PLift (PatternRowOK 240) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row241 : PLift (PatternRowOK 241) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row242 : PLift (PatternRowOK 242) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row243 : PLift (PatternRowOK 243) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row244 : PLift (PatternRowOK 244) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row245 : PLift (PatternRowOK 245) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row246 : PLift (PatternRowOK 246) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row247 : PLift (PatternRowOK 247) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row248 : PLift (PatternRowOK 248) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row249 : PLift (PatternRowOK 249) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row250 : PLift (PatternRowOK 250) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row251 : PLift (PatternRowOK 251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row252 : PLift (PatternRowOK 252) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row253 : PLift (PatternRowOK 253) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row254 : PLift (PatternRowOK 254) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row255 : PLift (PatternRowOK 255) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows03 {d : ℕ} (hL : 192 ≤ d) (hU : d ≤ 255) : PatternRowOK d := by
  interval_cases d
  · exact row192.down
  · exact row193.down
  · exact row194.down
  · exact row195.down
  · exact row196.down
  · exact row197.down
  · exact row198.down
  · exact row199.down
  · exact row200.down
  · exact row201.down
  · exact row202.down
  · exact row203.down
  · exact row204.down
  · exact row205.down
  · exact row206.down
  · exact row207.down
  · exact row208.down
  · exact row209.down
  · exact row210.down
  · exact row211.down
  · exact row212.down
  · exact row213.down
  · exact row214.down
  · exact row215.down
  · exact row216.down
  · exact row217.down
  · exact row218.down
  · exact row219.down
  · exact row220.down
  · exact row221.down
  · exact row222.down
  · exact row223.down
  · exact row224.down
  · exact row225.down
  · exact row226.down
  · exact row227.down
  · exact row228.down
  · exact row229.down
  · exact row230.down
  · exact row231.down
  · exact row232.down
  · exact row233.down
  · exact row234.down
  · exact row235.down
  · exact row236.down
  · exact row237.down
  · exact row238.down
  · exact row239.down
  · exact row240.down
  · exact row241.down
  · exact row242.down
  · exact row243.down
  · exact row244.down
  · exact row245.down
  · exact row246.down
  · exact row247.down
  · exact row248.down
  · exact row249.down
  · exact row250.down
  · exact row251.down
  · exact row252.down
  · exact row253.down
  · exact row254.down
  · exact row255.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row256 : PLift (PatternRowOK 256) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row257 : PLift (PatternRowOK 257) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row258 : PLift (PatternRowOK 258) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row259 : PLift (PatternRowOK 259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row260 : PLift (PatternRowOK 260) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row261 : PLift (PatternRowOK 261) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row262 : PLift (PatternRowOK 262) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row263 : PLift (PatternRowOK 263) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row264 : PLift (PatternRowOK 264) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row265 : PLift (PatternRowOK 265) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row266 : PLift (PatternRowOK 266) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row267 : PLift (PatternRowOK 267) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row268 : PLift (PatternRowOK 268) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row269 : PLift (PatternRowOK 269) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row270 : PLift (PatternRowOK 270) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row271 : PLift (PatternRowOK 271) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row272 : PLift (PatternRowOK 272) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row273 : PLift (PatternRowOK 273) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row274 : PLift (PatternRowOK 274) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row275 : PLift (PatternRowOK 275) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row276 : PLift (PatternRowOK 276) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row277 : PLift (PatternRowOK 277) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row278 : PLift (PatternRowOK 278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row279 : PLift (PatternRowOK 279) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row280 : PLift (PatternRowOK 280) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row281 : PLift (PatternRowOK 281) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row282 : PLift (PatternRowOK 282) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row283 : PLift (PatternRowOK 283) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row284 : PLift (PatternRowOK 284) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row285 : PLift (PatternRowOK 285) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row286 : PLift (PatternRowOK 286) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row287 : PLift (PatternRowOK 287) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row288 : PLift (PatternRowOK 288) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row289 : PLift (PatternRowOK 289) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row290 : PLift (PatternRowOK 290) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row291 : PLift (PatternRowOK 291) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row292 : PLift (PatternRowOK 292) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row293 : PLift (PatternRowOK 293) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row294 : PLift (PatternRowOK 294) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row295 : PLift (PatternRowOK 295) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row296 : PLift (PatternRowOK 296) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row297 : PLift (PatternRowOK 297) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row298 : PLift (PatternRowOK 298) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row299 : PLift (PatternRowOK 299) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row300 : PLift (PatternRowOK 300) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row301 : PLift (PatternRowOK 301) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row302 : PLift (PatternRowOK 302) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row303 : PLift (PatternRowOK 303) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row304 : PLift (PatternRowOK 304) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row305 : PLift (PatternRowOK 305) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row306 : PLift (PatternRowOK 306) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row307 : PLift (PatternRowOK 307) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row308 : PLift (PatternRowOK 308) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row309 : PLift (PatternRowOK 309) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row310 : PLift (PatternRowOK 310) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row311 : PLift (PatternRowOK 311) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row312 : PLift (PatternRowOK 312) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row313 : PLift (PatternRowOK 313) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row314 : PLift (PatternRowOK 314) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row315 : PLift (PatternRowOK 315) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row316 : PLift (PatternRowOK 316) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row317 : PLift (PatternRowOK 317) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row318 : PLift (PatternRowOK 318) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row319 : PLift (PatternRowOK 319) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows04 {d : ℕ} (hL : 256 ≤ d) (hU : d ≤ 319) : PatternRowOK d := by
  interval_cases d
  · exact row256.down
  · exact row257.down
  · exact row258.down
  · exact row259.down
  · exact row260.down
  · exact row261.down
  · exact row262.down
  · exact row263.down
  · exact row264.down
  · exact row265.down
  · exact row266.down
  · exact row267.down
  · exact row268.down
  · exact row269.down
  · exact row270.down
  · exact row271.down
  · exact row272.down
  · exact row273.down
  · exact row274.down
  · exact row275.down
  · exact row276.down
  · exact row277.down
  · exact row278.down
  · exact row279.down
  · exact row280.down
  · exact row281.down
  · exact row282.down
  · exact row283.down
  · exact row284.down
  · exact row285.down
  · exact row286.down
  · exact row287.down
  · exact row288.down
  · exact row289.down
  · exact row290.down
  · exact row291.down
  · exact row292.down
  · exact row293.down
  · exact row294.down
  · exact row295.down
  · exact row296.down
  · exact row297.down
  · exact row298.down
  · exact row299.down
  · exact row300.down
  · exact row301.down
  · exact row302.down
  · exact row303.down
  · exact row304.down
  · exact row305.down
  · exact row306.down
  · exact row307.down
  · exact row308.down
  · exact row309.down
  · exact row310.down
  · exact row311.down
  · exact row312.down
  · exact row313.down
  · exact row314.down
  · exact row315.down
  · exact row316.down
  · exact row317.down
  · exact row318.down
  · exact row319.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row320 : PLift (PatternRowOK 320) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row321 : PLift (PatternRowOK 321) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row322 : PLift (PatternRowOK 322) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row323 : PLift (PatternRowOK 323) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row324 : PLift (PatternRowOK 324) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row325 : PLift (PatternRowOK 325) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row326 : PLift (PatternRowOK 326) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row327 : PLift (PatternRowOK 327) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row328 : PLift (PatternRowOK 328) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row329 : PLift (PatternRowOK 329) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row330 : PLift (PatternRowOK 330) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row331 : PLift (PatternRowOK 331) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row332 : PLift (PatternRowOK 332) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row333 : PLift (PatternRowOK 333) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row334 : PLift (PatternRowOK 334) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row335 : PLift (PatternRowOK 335) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row336 : PLift (PatternRowOK 336) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row337 : PLift (PatternRowOK 337) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row338 : PLift (PatternRowOK 338) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row339 : PLift (PatternRowOK 339) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row340 : PLift (PatternRowOK 340) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row341 : PLift (PatternRowOK 341) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row342 : PLift (PatternRowOK 342) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row343 : PLift (PatternRowOK 343) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row344 : PLift (PatternRowOK 344) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row345 : PLift (PatternRowOK 345) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row346 : PLift (PatternRowOK 346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row347 : PLift (PatternRowOK 347) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row348 : PLift (PatternRowOK 348) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row349 : PLift (PatternRowOK 349) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row350 : PLift (PatternRowOK 350) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row351 : PLift (PatternRowOK 351) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row352 : PLift (PatternRowOK 352) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row353 : PLift (PatternRowOK 353) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row354 : PLift (PatternRowOK 354) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row355 : PLift (PatternRowOK 355) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row356 : PLift (PatternRowOK 356) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row357 : PLift (PatternRowOK 357) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row358 : PLift (PatternRowOK 358) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row359 : PLift (PatternRowOK 359) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row360 : PLift (PatternRowOK 360) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row361 : PLift (PatternRowOK 361) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row362 : PLift (PatternRowOK 362) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row363 : PLift (PatternRowOK 363) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row364 : PLift (PatternRowOK 364) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row365 : PLift (PatternRowOK 365) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row366 : PLift (PatternRowOK 366) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row367 : PLift (PatternRowOK 367) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row368 : PLift (PatternRowOK 368) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row369 : PLift (PatternRowOK 369) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row370 : PLift (PatternRowOK 370) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row371 : PLift (PatternRowOK 371) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row372 : PLift (PatternRowOK 372) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row373 : PLift (PatternRowOK 373) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row374 : PLift (PatternRowOK 374) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row375 : PLift (PatternRowOK 375) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row376 : PLift (PatternRowOK 376) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row377 : PLift (PatternRowOK 377) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row378 : PLift (PatternRowOK 378) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row379 : PLift (PatternRowOK 379) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row380 : PLift (PatternRowOK 380) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row381 : PLift (PatternRowOK 381) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row382 : PLift (PatternRowOK 382) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row383 : PLift (PatternRowOK 383) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows05 {d : ℕ} (hL : 320 ≤ d) (hU : d ≤ 383) : PatternRowOK d := by
  interval_cases d
  · exact row320.down
  · exact row321.down
  · exact row322.down
  · exact row323.down
  · exact row324.down
  · exact row325.down
  · exact row326.down
  · exact row327.down
  · exact row328.down
  · exact row329.down
  · exact row330.down
  · exact row331.down
  · exact row332.down
  · exact row333.down
  · exact row334.down
  · exact row335.down
  · exact row336.down
  · exact row337.down
  · exact row338.down
  · exact row339.down
  · exact row340.down
  · exact row341.down
  · exact row342.down
  · exact row343.down
  · exact row344.down
  · exact row345.down
  · exact row346.down
  · exact row347.down
  · exact row348.down
  · exact row349.down
  · exact row350.down
  · exact row351.down
  · exact row352.down
  · exact row353.down
  · exact row354.down
  · exact row355.down
  · exact row356.down
  · exact row357.down
  · exact row358.down
  · exact row359.down
  · exact row360.down
  · exact row361.down
  · exact row362.down
  · exact row363.down
  · exact row364.down
  · exact row365.down
  · exact row366.down
  · exact row367.down
  · exact row368.down
  · exact row369.down
  · exact row370.down
  · exact row371.down
  · exact row372.down
  · exact row373.down
  · exact row374.down
  · exact row375.down
  · exact row376.down
  · exact row377.down
  · exact row378.down
  · exact row379.down
  · exact row380.down
  · exact row381.down
  · exact row382.down
  · exact row383.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row384 : PLift (PatternRowOK 384) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row385 : PLift (PatternRowOK 385) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row386 : PLift (PatternRowOK 386) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row387 : PLift (PatternRowOK 387) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row388 : PLift (PatternRowOK 388) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row389 : PLift (PatternRowOK 389) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row390 : PLift (PatternRowOK 390) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row391 : PLift (PatternRowOK 391) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row392 : PLift (PatternRowOK 392) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row393 : PLift (PatternRowOK 393) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row394 : PLift (PatternRowOK 394) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row395 : PLift (PatternRowOK 395) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row396 : PLift (PatternRowOK 396) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row397 : PLift (PatternRowOK 397) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row398 : PLift (PatternRowOK 398) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row399 : PLift (PatternRowOK 399) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row400 : PLift (PatternRowOK 400) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row401 : PLift (PatternRowOK 401) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row402 : PLift (PatternRowOK 402) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row403 : PLift (PatternRowOK 403) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row404 : PLift (PatternRowOK 404) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row405 : PLift (PatternRowOK 405) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row406 : PLift (PatternRowOK 406) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row407 : PLift (PatternRowOK 407) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row408 : PLift (PatternRowOK 408) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row409 : PLift (PatternRowOK 409) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row410 : PLift (PatternRowOK 410) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row411 : PLift (PatternRowOK 411) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row412 : PLift (PatternRowOK 412) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row413 : PLift (PatternRowOK 413) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row414 : PLift (PatternRowOK 414) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row415 : PLift (PatternRowOK 415) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row416 : PLift (PatternRowOK 416) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row417 : PLift (PatternRowOK 417) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row418 : PLift (PatternRowOK 418) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row419 : PLift (PatternRowOK 419) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row420 : PLift (PatternRowOK 420) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row421 : PLift (PatternRowOK 421) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row422 : PLift (PatternRowOK 422) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row423 : PLift (PatternRowOK 423) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row424 : PLift (PatternRowOK 424) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row425 : PLift (PatternRowOK 425) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row426 : PLift (PatternRowOK 426) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row427 : PLift (PatternRowOK 427) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row428 : PLift (PatternRowOK 428) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row429 : PLift (PatternRowOK 429) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row430 : PLift (PatternRowOK 430) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row431 : PLift (PatternRowOK 431) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row432 : PLift (PatternRowOK 432) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row433 : PLift (PatternRowOK 433) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row434 : PLift (PatternRowOK 434) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row435 : PLift (PatternRowOK 435) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row436 : PLift (PatternRowOK 436) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row437 : PLift (PatternRowOK 437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row438 : PLift (PatternRowOK 438) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row439 : PLift (PatternRowOK 439) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row440 : PLift (PatternRowOK 440) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row441 : PLift (PatternRowOK 441) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row442 : PLift (PatternRowOK 442) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row443 : PLift (PatternRowOK 443) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row444 : PLift (PatternRowOK 444) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row445 : PLift (PatternRowOK 445) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row446 : PLift (PatternRowOK 446) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row447 : PLift (PatternRowOK 447) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows06 {d : ℕ} (hL : 384 ≤ d) (hU : d ≤ 447) : PatternRowOK d := by
  interval_cases d
  · exact row384.down
  · exact row385.down
  · exact row386.down
  · exact row387.down
  · exact row388.down
  · exact row389.down
  · exact row390.down
  · exact row391.down
  · exact row392.down
  · exact row393.down
  · exact row394.down
  · exact row395.down
  · exact row396.down
  · exact row397.down
  · exact row398.down
  · exact row399.down
  · exact row400.down
  · exact row401.down
  · exact row402.down
  · exact row403.down
  · exact row404.down
  · exact row405.down
  · exact row406.down
  · exact row407.down
  · exact row408.down
  · exact row409.down
  · exact row410.down
  · exact row411.down
  · exact row412.down
  · exact row413.down
  · exact row414.down
  · exact row415.down
  · exact row416.down
  · exact row417.down
  · exact row418.down
  · exact row419.down
  · exact row420.down
  · exact row421.down
  · exact row422.down
  · exact row423.down
  · exact row424.down
  · exact row425.down
  · exact row426.down
  · exact row427.down
  · exact row428.down
  · exact row429.down
  · exact row430.down
  · exact row431.down
  · exact row432.down
  · exact row433.down
  · exact row434.down
  · exact row435.down
  · exact row436.down
  · exact row437.down
  · exact row438.down
  · exact row439.down
  · exact row440.down
  · exact row441.down
  · exact row442.down
  · exact row443.down
  · exact row444.down
  · exact row445.down
  · exact row446.down
  · exact row447.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row448 : PLift (PatternRowOK 448) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row449 : PLift (PatternRowOK 449) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row450 : PLift (PatternRowOK 450) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row451 : PLift (PatternRowOK 451) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row452 : PLift (PatternRowOK 452) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row453 : PLift (PatternRowOK 453) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row454 : PLift (PatternRowOK 454) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row455 : PLift (PatternRowOK 455) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row456 : PLift (PatternRowOK 456) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row457 : PLift (PatternRowOK 457) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row458 : PLift (PatternRowOK 458) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row459 : PLift (PatternRowOK 459) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row460 : PLift (PatternRowOK 460) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row461 : PLift (PatternRowOK 461) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row462 : PLift (PatternRowOK 462) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row463 : PLift (PatternRowOK 463) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row464 : PLift (PatternRowOK 464) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row465 : PLift (PatternRowOK 465) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row466 : PLift (PatternRowOK 466) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row467 : PLift (PatternRowOK 467) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row468 : PLift (PatternRowOK 468) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row469 : PLift (PatternRowOK 469) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row470 : PLift (PatternRowOK 470) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row471 : PLift (PatternRowOK 471) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row472 : PLift (PatternRowOK 472) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row473 : PLift (PatternRowOK 473) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row474 : PLift (PatternRowOK 474) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row475 : PLift (PatternRowOK 475) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row476 : PLift (PatternRowOK 476) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row477 : PLift (PatternRowOK 477) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row478 : PLift (PatternRowOK 478) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row479 : PLift (PatternRowOK 479) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row480 : PLift (PatternRowOK 480) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row481 : PLift (PatternRowOK 481) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row482 : PLift (PatternRowOK 482) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row483 : PLift (PatternRowOK 483) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row484 : PLift (PatternRowOK 484) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row485 : PLift (PatternRowOK 485) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row486 : PLift (PatternRowOK 486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row487 : PLift (PatternRowOK 487) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row488 : PLift (PatternRowOK 488) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row489 : PLift (PatternRowOK 489) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row490 : PLift (PatternRowOK 490) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row491 : PLift (PatternRowOK 491) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row492 : PLift (PatternRowOK 492) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row493 : PLift (PatternRowOK 493) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row494 : PLift (PatternRowOK 494) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row495 : PLift (PatternRowOK 495) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row496 : PLift (PatternRowOK 496) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row497 : PLift (PatternRowOK 497) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row498 : PLift (PatternRowOK 498) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row499 : PLift (PatternRowOK 499) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row500 : PLift (PatternRowOK 500) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row501 : PLift (PatternRowOK 501) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row502 : PLift (PatternRowOK 502) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row503 : PLift (PatternRowOK 503) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row504 : PLift (PatternRowOK 504) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row505 : PLift (PatternRowOK 505) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row506 : PLift (PatternRowOK 506) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row507 : PLift (PatternRowOK 507) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row508 : PLift (PatternRowOK 508) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row509 : PLift (PatternRowOK 509) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row510 : PLift (PatternRowOK 510) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row511 : PLift (PatternRowOK 511) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows07 {d : ℕ} (hL : 448 ≤ d) (hU : d ≤ 511) : PatternRowOK d := by
  interval_cases d
  · exact row448.down
  · exact row449.down
  · exact row450.down
  · exact row451.down
  · exact row452.down
  · exact row453.down
  · exact row454.down
  · exact row455.down
  · exact row456.down
  · exact row457.down
  · exact row458.down
  · exact row459.down
  · exact row460.down
  · exact row461.down
  · exact row462.down
  · exact row463.down
  · exact row464.down
  · exact row465.down
  · exact row466.down
  · exact row467.down
  · exact row468.down
  · exact row469.down
  · exact row470.down
  · exact row471.down
  · exact row472.down
  · exact row473.down
  · exact row474.down
  · exact row475.down
  · exact row476.down
  · exact row477.down
  · exact row478.down
  · exact row479.down
  · exact row480.down
  · exact row481.down
  · exact row482.down
  · exact row483.down
  · exact row484.down
  · exact row485.down
  · exact row486.down
  · exact row487.down
  · exact row488.down
  · exact row489.down
  · exact row490.down
  · exact row491.down
  · exact row492.down
  · exact row493.down
  · exact row494.down
  · exact row495.down
  · exact row496.down
  · exact row497.down
  · exact row498.down
  · exact row499.down
  · exact row500.down
  · exact row501.down
  · exact row502.down
  · exact row503.down
  · exact row504.down
  · exact row505.down
  · exact row506.down
  · exact row507.down
  · exact row508.down
  · exact row509.down
  · exact row510.down
  · exact row511.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row512 : PLift (PatternRowOK 512) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row513 : PLift (PatternRowOK 513) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row514 : PLift (PatternRowOK 514) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row515 : PLift (PatternRowOK 515) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row516 : PLift (PatternRowOK 516) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row517 : PLift (PatternRowOK 517) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row518 : PLift (PatternRowOK 518) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row519 : PLift (PatternRowOK 519) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row520 : PLift (PatternRowOK 520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row521 : PLift (PatternRowOK 521) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row522 : PLift (PatternRowOK 522) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row523 : PLift (PatternRowOK 523) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row524 : PLift (PatternRowOK 524) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row525 : PLift (PatternRowOK 525) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row526 : PLift (PatternRowOK 526) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row527 : PLift (PatternRowOK 527) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row528 : PLift (PatternRowOK 528) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row529 : PLift (PatternRowOK 529) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row530 : PLift (PatternRowOK 530) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row531 : PLift (PatternRowOK 531) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row532 : PLift (PatternRowOK 532) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row533 : PLift (PatternRowOK 533) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row534 : PLift (PatternRowOK 534) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row535 : PLift (PatternRowOK 535) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row536 : PLift (PatternRowOK 536) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row537 : PLift (PatternRowOK 537) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row538 : PLift (PatternRowOK 538) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row539 : PLift (PatternRowOK 539) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row540 : PLift (PatternRowOK 540) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row541 : PLift (PatternRowOK 541) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row542 : PLift (PatternRowOK 542) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row543 : PLift (PatternRowOK 543) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row544 : PLift (PatternRowOK 544) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row545 : PLift (PatternRowOK 545) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row546 : PLift (PatternRowOK 546) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row547 : PLift (PatternRowOK 547) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row548 : PLift (PatternRowOK 548) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row549 : PLift (PatternRowOK 549) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row550 : PLift (PatternRowOK 550) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row551 : PLift (PatternRowOK 551) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row552 : PLift (PatternRowOK 552) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row553 : PLift (PatternRowOK 553) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row554 : PLift (PatternRowOK 554) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row555 : PLift (PatternRowOK 555) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row556 : PLift (PatternRowOK 556) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row557 : PLift (PatternRowOK 557) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row558 : PLift (PatternRowOK 558) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row559 : PLift (PatternRowOK 559) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row560 : PLift (PatternRowOK 560) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row561 : PLift (PatternRowOK 561) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row562 : PLift (PatternRowOK 562) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row563 : PLift (PatternRowOK 563) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row564 : PLift (PatternRowOK 564) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row565 : PLift (PatternRowOK 565) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row566 : PLift (PatternRowOK 566) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row567 : PLift (PatternRowOK 567) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row568 : PLift (PatternRowOK 568) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row569 : PLift (PatternRowOK 569) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row570 : PLift (PatternRowOK 570) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row571 : PLift (PatternRowOK 571) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row572 : PLift (PatternRowOK 572) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row573 : PLift (PatternRowOK 573) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row574 : PLift (PatternRowOK 574) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row575 : PLift (PatternRowOK 575) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows08 {d : ℕ} (hL : 512 ≤ d) (hU : d ≤ 575) : PatternRowOK d := by
  interval_cases d
  · exact row512.down
  · exact row513.down
  · exact row514.down
  · exact row515.down
  · exact row516.down
  · exact row517.down
  · exact row518.down
  · exact row519.down
  · exact row520.down
  · exact row521.down
  · exact row522.down
  · exact row523.down
  · exact row524.down
  · exact row525.down
  · exact row526.down
  · exact row527.down
  · exact row528.down
  · exact row529.down
  · exact row530.down
  · exact row531.down
  · exact row532.down
  · exact row533.down
  · exact row534.down
  · exact row535.down
  · exact row536.down
  · exact row537.down
  · exact row538.down
  · exact row539.down
  · exact row540.down
  · exact row541.down
  · exact row542.down
  · exact row543.down
  · exact row544.down
  · exact row545.down
  · exact row546.down
  · exact row547.down
  · exact row548.down
  · exact row549.down
  · exact row550.down
  · exact row551.down
  · exact row552.down
  · exact row553.down
  · exact row554.down
  · exact row555.down
  · exact row556.down
  · exact row557.down
  · exact row558.down
  · exact row559.down
  · exact row560.down
  · exact row561.down
  · exact row562.down
  · exact row563.down
  · exact row564.down
  · exact row565.down
  · exact row566.down
  · exact row567.down
  · exact row568.down
  · exact row569.down
  · exact row570.down
  · exact row571.down
  · exact row572.down
  · exact row573.down
  · exact row574.down
  · exact row575.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row576 : PLift (PatternRowOK 576) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row577 : PLift (PatternRowOK 577) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row578 : PLift (PatternRowOK 578) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row579 : PLift (PatternRowOK 579) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row580 : PLift (PatternRowOK 580) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row581 : PLift (PatternRowOK 581) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row582 : PLift (PatternRowOK 582) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row583 : PLift (PatternRowOK 583) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row584 : PLift (PatternRowOK 584) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row585 : PLift (PatternRowOK 585) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row586 : PLift (PatternRowOK 586) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row587 : PLift (PatternRowOK 587) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row588 : PLift (PatternRowOK 588) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row589 : PLift (PatternRowOK 589) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row590 : PLift (PatternRowOK 590) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row591 : PLift (PatternRowOK 591) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row592 : PLift (PatternRowOK 592) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row593 : PLift (PatternRowOK 593) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row594 : PLift (PatternRowOK 594) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row595 : PLift (PatternRowOK 595) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row596 : PLift (PatternRowOK 596) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row597 : PLift (PatternRowOK 597) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row598 : PLift (PatternRowOK 598) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row599 : PLift (PatternRowOK 599) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row600 : PLift (PatternRowOK 600) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row601 : PLift (PatternRowOK 601) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row602 : PLift (PatternRowOK 602) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row603 : PLift (PatternRowOK 603) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row604 : PLift (PatternRowOK 604) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row605 : PLift (PatternRowOK 605) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row606 : PLift (PatternRowOK 606) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row607 : PLift (PatternRowOK 607) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row608 : PLift (PatternRowOK 608) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row609 : PLift (PatternRowOK 609) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row610 : PLift (PatternRowOK 610) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row611 : PLift (PatternRowOK 611) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row612 : PLift (PatternRowOK 612) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row613 : PLift (PatternRowOK 613) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row614 : PLift (PatternRowOK 614) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row615 : PLift (PatternRowOK 615) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row616 : PLift (PatternRowOK 616) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row617 : PLift (PatternRowOK 617) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row618 : PLift (PatternRowOK 618) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row619 : PLift (PatternRowOK 619) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row620 : PLift (PatternRowOK 620) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row621 : PLift (PatternRowOK 621) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row622 : PLift (PatternRowOK 622) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row623 : PLift (PatternRowOK 623) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row624 : PLift (PatternRowOK 624) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row625 : PLift (PatternRowOK 625) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row626 : PLift (PatternRowOK 626) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row627 : PLift (PatternRowOK 627) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row628 : PLift (PatternRowOK 628) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row629 : PLift (PatternRowOK 629) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row630 : PLift (PatternRowOK 630) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row631 : PLift (PatternRowOK 631) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row632 : PLift (PatternRowOK 632) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row633 : PLift (PatternRowOK 633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row634 : PLift (PatternRowOK 634) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row635 : PLift (PatternRowOK 635) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row636 : PLift (PatternRowOK 636) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row637 : PLift (PatternRowOK 637) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row638 : PLift (PatternRowOK 638) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row639 : PLift (PatternRowOK 639) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows09 {d : ℕ} (hL : 576 ≤ d) (hU : d ≤ 639) : PatternRowOK d := by
  interval_cases d
  · exact row576.down
  · exact row577.down
  · exact row578.down
  · exact row579.down
  · exact row580.down
  · exact row581.down
  · exact row582.down
  · exact row583.down
  · exact row584.down
  · exact row585.down
  · exact row586.down
  · exact row587.down
  · exact row588.down
  · exact row589.down
  · exact row590.down
  · exact row591.down
  · exact row592.down
  · exact row593.down
  · exact row594.down
  · exact row595.down
  · exact row596.down
  · exact row597.down
  · exact row598.down
  · exact row599.down
  · exact row600.down
  · exact row601.down
  · exact row602.down
  · exact row603.down
  · exact row604.down
  · exact row605.down
  · exact row606.down
  · exact row607.down
  · exact row608.down
  · exact row609.down
  · exact row610.down
  · exact row611.down
  · exact row612.down
  · exact row613.down
  · exact row614.down
  · exact row615.down
  · exact row616.down
  · exact row617.down
  · exact row618.down
  · exact row619.down
  · exact row620.down
  · exact row621.down
  · exact row622.down
  · exact row623.down
  · exact row624.down
  · exact row625.down
  · exact row626.down
  · exact row627.down
  · exact row628.down
  · exact row629.down
  · exact row630.down
  · exact row631.down
  · exact row632.down
  · exact row633.down
  · exact row634.down
  · exact row635.down
  · exact row636.down
  · exact row637.down
  · exact row638.down
  · exact row639.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row640 : PLift (PatternRowOK 640) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row641 : PLift (PatternRowOK 641) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row642 : PLift (PatternRowOK 642) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row643 : PLift (PatternRowOK 643) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row644 : PLift (PatternRowOK 644) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row645 : PLift (PatternRowOK 645) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row646 : PLift (PatternRowOK 646) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row647 : PLift (PatternRowOK 647) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row648 : PLift (PatternRowOK 648) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row649 : PLift (PatternRowOK 649) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row650 : PLift (PatternRowOK 650) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row651 : PLift (PatternRowOK 651) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row652 : PLift (PatternRowOK 652) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row653 : PLift (PatternRowOK 653) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row654 : PLift (PatternRowOK 654) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row655 : PLift (PatternRowOK 655) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row656 : PLift (PatternRowOK 656) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row657 : PLift (PatternRowOK 657) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row658 : PLift (PatternRowOK 658) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row659 : PLift (PatternRowOK 659) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row660 : PLift (PatternRowOK 660) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row661 : PLift (PatternRowOK 661) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row662 : PLift (PatternRowOK 662) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row663 : PLift (PatternRowOK 663) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row664 : PLift (PatternRowOK 664) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row665 : PLift (PatternRowOK 665) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row666 : PLift (PatternRowOK 666) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row667 : PLift (PatternRowOK 667) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row668 : PLift (PatternRowOK 668) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row669 : PLift (PatternRowOK 669) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row670 : PLift (PatternRowOK 670) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row671 : PLift (PatternRowOK 671) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row672 : PLift (PatternRowOK 672) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row673 : PLift (PatternRowOK 673) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row674 : PLift (PatternRowOK 674) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row675 : PLift (PatternRowOK 675) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row676 : PLift (PatternRowOK 676) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row677 : PLift (PatternRowOK 677) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row678 : PLift (PatternRowOK 678) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row679 : PLift (PatternRowOK 679) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row680 : PLift (PatternRowOK 680) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row681 : PLift (PatternRowOK 681) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row682 : PLift (PatternRowOK 682) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row683 : PLift (PatternRowOK 683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row684 : PLift (PatternRowOK 684) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row685 : PLift (PatternRowOK 685) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row686 : PLift (PatternRowOK 686) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row687 : PLift (PatternRowOK 687) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row688 : PLift (PatternRowOK 688) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row689 : PLift (PatternRowOK 689) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row690 : PLift (PatternRowOK 690) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row691 : PLift (PatternRowOK 691) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row692 : PLift (PatternRowOK 692) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row693 : PLift (PatternRowOK 693) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row694 : PLift (PatternRowOK 694) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row695 : PLift (PatternRowOK 695) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row696 : PLift (PatternRowOK 696) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row697 : PLift (PatternRowOK 697) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row698 : PLift (PatternRowOK 698) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row699 : PLift (PatternRowOK 699) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row700 : PLift (PatternRowOK 700) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row701 : PLift (PatternRowOK 701) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row702 : PLift (PatternRowOK 702) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row703 : PLift (PatternRowOK 703) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows10 {d : ℕ} (hL : 640 ≤ d) (hU : d ≤ 703) : PatternRowOK d := by
  interval_cases d
  · exact row640.down
  · exact row641.down
  · exact row642.down
  · exact row643.down
  · exact row644.down
  · exact row645.down
  · exact row646.down
  · exact row647.down
  · exact row648.down
  · exact row649.down
  · exact row650.down
  · exact row651.down
  · exact row652.down
  · exact row653.down
  · exact row654.down
  · exact row655.down
  · exact row656.down
  · exact row657.down
  · exact row658.down
  · exact row659.down
  · exact row660.down
  · exact row661.down
  · exact row662.down
  · exact row663.down
  · exact row664.down
  · exact row665.down
  · exact row666.down
  · exact row667.down
  · exact row668.down
  · exact row669.down
  · exact row670.down
  · exact row671.down
  · exact row672.down
  · exact row673.down
  · exact row674.down
  · exact row675.down
  · exact row676.down
  · exact row677.down
  · exact row678.down
  · exact row679.down
  · exact row680.down
  · exact row681.down
  · exact row682.down
  · exact row683.down
  · exact row684.down
  · exact row685.down
  · exact row686.down
  · exact row687.down
  · exact row688.down
  · exact row689.down
  · exact row690.down
  · exact row691.down
  · exact row692.down
  · exact row693.down
  · exact row694.down
  · exact row695.down
  · exact row696.down
  · exact row697.down
  · exact row698.down
  · exact row699.down
  · exact row700.down
  · exact row701.down
  · exact row702.down
  · exact row703.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row704 : PLift (PatternRowOK 704) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row705 : PLift (PatternRowOK 705) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row706 : PLift (PatternRowOK 706) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row707 : PLift (PatternRowOK 707) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row708 : PLift (PatternRowOK 708) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row709 : PLift (PatternRowOK 709) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row710 : PLift (PatternRowOK 710) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row711 : PLift (PatternRowOK 711) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row712 : PLift (PatternRowOK 712) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row713 : PLift (PatternRowOK 713) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row714 : PLift (PatternRowOK 714) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row715 : PLift (PatternRowOK 715) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row716 : PLift (PatternRowOK 716) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row717 : PLift (PatternRowOK 717) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row718 : PLift (PatternRowOK 718) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row719 : PLift (PatternRowOK 719) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row720 : PLift (PatternRowOK 720) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row721 : PLift (PatternRowOK 721) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row722 : PLift (PatternRowOK 722) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row723 : PLift (PatternRowOK 723) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row724 : PLift (PatternRowOK 724) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row725 : PLift (PatternRowOK 725) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row726 : PLift (PatternRowOK 726) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row727 : PLift (PatternRowOK 727) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row728 : PLift (PatternRowOK 728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row729 : PLift (PatternRowOK 729) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row730 : PLift (PatternRowOK 730) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row731 : PLift (PatternRowOK 731) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row732 : PLift (PatternRowOK 732) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row733 : PLift (PatternRowOK 733) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row734 : PLift (PatternRowOK 734) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row735 : PLift (PatternRowOK 735) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row736 : PLift (PatternRowOK 736) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row737 : PLift (PatternRowOK 737) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row738 : PLift (PatternRowOK 738) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row739 : PLift (PatternRowOK 739) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row740 : PLift (PatternRowOK 740) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row741 : PLift (PatternRowOK 741) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row742 : PLift (PatternRowOK 742) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row743 : PLift (PatternRowOK 743) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row744 : PLift (PatternRowOK 744) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row745 : PLift (PatternRowOK 745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row746 : PLift (PatternRowOK 746) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row747 : PLift (PatternRowOK 747) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row748 : PLift (PatternRowOK 748) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row749 : PLift (PatternRowOK 749) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row750 : PLift (PatternRowOK 750) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row751 : PLift (PatternRowOK 751) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row752 : PLift (PatternRowOK 752) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row753 : PLift (PatternRowOK 753) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row754 : PLift (PatternRowOK 754) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row755 : PLift (PatternRowOK 755) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row756 : PLift (PatternRowOK 756) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row757 : PLift (PatternRowOK 757) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row758 : PLift (PatternRowOK 758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row759 : PLift (PatternRowOK 759) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row760 : PLift (PatternRowOK 760) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row761 : PLift (PatternRowOK 761) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row762 : PLift (PatternRowOK 762) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row763 : PLift (PatternRowOK 763) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row764 : PLift (PatternRowOK 764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row765 : PLift (PatternRowOK 765) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row766 : PLift (PatternRowOK 766) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row767 : PLift (PatternRowOK 767) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows11 {d : ℕ} (hL : 704 ≤ d) (hU : d ≤ 767) : PatternRowOK d := by
  interval_cases d
  · exact row704.down
  · exact row705.down
  · exact row706.down
  · exact row707.down
  · exact row708.down
  · exact row709.down
  · exact row710.down
  · exact row711.down
  · exact row712.down
  · exact row713.down
  · exact row714.down
  · exact row715.down
  · exact row716.down
  · exact row717.down
  · exact row718.down
  · exact row719.down
  · exact row720.down
  · exact row721.down
  · exact row722.down
  · exact row723.down
  · exact row724.down
  · exact row725.down
  · exact row726.down
  · exact row727.down
  · exact row728.down
  · exact row729.down
  · exact row730.down
  · exact row731.down
  · exact row732.down
  · exact row733.down
  · exact row734.down
  · exact row735.down
  · exact row736.down
  · exact row737.down
  · exact row738.down
  · exact row739.down
  · exact row740.down
  · exact row741.down
  · exact row742.down
  · exact row743.down
  · exact row744.down
  · exact row745.down
  · exact row746.down
  · exact row747.down
  · exact row748.down
  · exact row749.down
  · exact row750.down
  · exact row751.down
  · exact row752.down
  · exact row753.down
  · exact row754.down
  · exact row755.down
  · exact row756.down
  · exact row757.down
  · exact row758.down
  · exact row759.down
  · exact row760.down
  · exact row761.down
  · exact row762.down
  · exact row763.down
  · exact row764.down
  · exact row765.down
  · exact row766.down
  · exact row767.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row768 : PLift (PatternRowOK 768) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row769 : PLift (PatternRowOK 769) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row770 : PLift (PatternRowOK 770) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row771 : PLift (PatternRowOK 771) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row772 : PLift (PatternRowOK 772) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row773 : PLift (PatternRowOK 773) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row774 : PLift (PatternRowOK 774) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row775 : PLift (PatternRowOK 775) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row776 : PLift (PatternRowOK 776) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row777 : PLift (PatternRowOK 777) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row778 : PLift (PatternRowOK 778) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row779 : PLift (PatternRowOK 779) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row780 : PLift (PatternRowOK 780) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row781 : PLift (PatternRowOK 781) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row782 : PLift (PatternRowOK 782) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row783 : PLift (PatternRowOK 783) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row784 : PLift (PatternRowOK 784) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row785 : PLift (PatternRowOK 785) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row786 : PLift (PatternRowOK 786) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row787 : PLift (PatternRowOK 787) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row788 : PLift (PatternRowOK 788) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row789 : PLift (PatternRowOK 789) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row790 : PLift (PatternRowOK 790) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row791 : PLift (PatternRowOK 791) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row792 : PLift (PatternRowOK 792) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row793 : PLift (PatternRowOK 793) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row794 : PLift (PatternRowOK 794) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row795 : PLift (PatternRowOK 795) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row796 : PLift (PatternRowOK 796) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row797 : PLift (PatternRowOK 797) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row798 : PLift (PatternRowOK 798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row799 : PLift (PatternRowOK 799) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row800 : PLift (PatternRowOK 800) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row801 : PLift (PatternRowOK 801) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row802 : PLift (PatternRowOK 802) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row803 : PLift (PatternRowOK 803) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row804 : PLift (PatternRowOK 804) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row805 : PLift (PatternRowOK 805) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row806 : PLift (PatternRowOK 806) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row807 : PLift (PatternRowOK 807) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row808 : PLift (PatternRowOK 808) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row809 : PLift (PatternRowOK 809) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row810 : PLift (PatternRowOK 810) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row811 : PLift (PatternRowOK 811) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row812 : PLift (PatternRowOK 812) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row813 : PLift (PatternRowOK 813) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row814 : PLift (PatternRowOK 814) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row815 : PLift (PatternRowOK 815) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row816 : PLift (PatternRowOK 816) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row817 : PLift (PatternRowOK 817) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row818 : PLift (PatternRowOK 818) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row819 : PLift (PatternRowOK 819) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row820 : PLift (PatternRowOK 820) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row821 : PLift (PatternRowOK 821) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row822 : PLift (PatternRowOK 822) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row823 : PLift (PatternRowOK 823) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row824 : PLift (PatternRowOK 824) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row825 : PLift (PatternRowOK 825) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row826 : PLift (PatternRowOK 826) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row827 : PLift (PatternRowOK 827) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row828 : PLift (PatternRowOK 828) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row829 : PLift (PatternRowOK 829) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row830 : PLift (PatternRowOK 830) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row831 : PLift (PatternRowOK 831) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows12 {d : ℕ} (hL : 768 ≤ d) (hU : d ≤ 831) : PatternRowOK d := by
  interval_cases d
  · exact row768.down
  · exact row769.down
  · exact row770.down
  · exact row771.down
  · exact row772.down
  · exact row773.down
  · exact row774.down
  · exact row775.down
  · exact row776.down
  · exact row777.down
  · exact row778.down
  · exact row779.down
  · exact row780.down
  · exact row781.down
  · exact row782.down
  · exact row783.down
  · exact row784.down
  · exact row785.down
  · exact row786.down
  · exact row787.down
  · exact row788.down
  · exact row789.down
  · exact row790.down
  · exact row791.down
  · exact row792.down
  · exact row793.down
  · exact row794.down
  · exact row795.down
  · exact row796.down
  · exact row797.down
  · exact row798.down
  · exact row799.down
  · exact row800.down
  · exact row801.down
  · exact row802.down
  · exact row803.down
  · exact row804.down
  · exact row805.down
  · exact row806.down
  · exact row807.down
  · exact row808.down
  · exact row809.down
  · exact row810.down
  · exact row811.down
  · exact row812.down
  · exact row813.down
  · exact row814.down
  · exact row815.down
  · exact row816.down
  · exact row817.down
  · exact row818.down
  · exact row819.down
  · exact row820.down
  · exact row821.down
  · exact row822.down
  · exact row823.down
  · exact row824.down
  · exact row825.down
  · exact row826.down
  · exact row827.down
  · exact row828.down
  · exact row829.down
  · exact row830.down
  · exact row831.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row832 : PLift (PatternRowOK 832) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row833 : PLift (PatternRowOK 833) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row834 : PLift (PatternRowOK 834) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row835 : PLift (PatternRowOK 835) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row836 : PLift (PatternRowOK 836) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row837 : PLift (PatternRowOK 837) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row838 : PLift (PatternRowOK 838) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row839 : PLift (PatternRowOK 839) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row840 : PLift (PatternRowOK 840) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row841 : PLift (PatternRowOK 841) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row842 : PLift (PatternRowOK 842) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row843 : PLift (PatternRowOK 843) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row844 : PLift (PatternRowOK 844) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row845 : PLift (PatternRowOK 845) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row846 : PLift (PatternRowOK 846) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row847 : PLift (PatternRowOK 847) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row848 : PLift (PatternRowOK 848) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row849 : PLift (PatternRowOK 849) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row850 : PLift (PatternRowOK 850) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row851 : PLift (PatternRowOK 851) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row852 : PLift (PatternRowOK 852) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row853 : PLift (PatternRowOK 853) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row854 : PLift (PatternRowOK 854) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row855 : PLift (PatternRowOK 855) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row856 : PLift (PatternRowOK 856) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row857 : PLift (PatternRowOK 857) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row858 : PLift (PatternRowOK 858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row859 : PLift (PatternRowOK 859) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row860 : PLift (PatternRowOK 860) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row861 : PLift (PatternRowOK 861) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row862 : PLift (PatternRowOK 862) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row863 : PLift (PatternRowOK 863) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row864 : PLift (PatternRowOK 864) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row865 : PLift (PatternRowOK 865) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row866 : PLift (PatternRowOK 866) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row867 : PLift (PatternRowOK 867) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row868 : PLift (PatternRowOK 868) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row869 : PLift (PatternRowOK 869) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row870 : PLift (PatternRowOK 870) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row871 : PLift (PatternRowOK 871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row872 : PLift (PatternRowOK 872) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row873 : PLift (PatternRowOK 873) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row874 : PLift (PatternRowOK 874) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row875 : PLift (PatternRowOK 875) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row876 : PLift (PatternRowOK 876) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row877 : PLift (PatternRowOK 877) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row878 : PLift (PatternRowOK 878) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row879 : PLift (PatternRowOK 879) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row880 : PLift (PatternRowOK 880) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row881 : PLift (PatternRowOK 881) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row882 : PLift (PatternRowOK 882) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row883 : PLift (PatternRowOK 883) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row884 : PLift (PatternRowOK 884) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row885 : PLift (PatternRowOK 885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row886 : PLift (PatternRowOK 886) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row887 : PLift (PatternRowOK 887) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row888 : PLift (PatternRowOK 888) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row889 : PLift (PatternRowOK 889) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row890 : PLift (PatternRowOK 890) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row891 : PLift (PatternRowOK 891) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row892 : PLift (PatternRowOK 892) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row893 : PLift (PatternRowOK 893) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row894 : PLift (PatternRowOK 894) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row895 : PLift (PatternRowOK 895) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows13 {d : ℕ} (hL : 832 ≤ d) (hU : d ≤ 895) : PatternRowOK d := by
  interval_cases d
  · exact row832.down
  · exact row833.down
  · exact row834.down
  · exact row835.down
  · exact row836.down
  · exact row837.down
  · exact row838.down
  · exact row839.down
  · exact row840.down
  · exact row841.down
  · exact row842.down
  · exact row843.down
  · exact row844.down
  · exact row845.down
  · exact row846.down
  · exact row847.down
  · exact row848.down
  · exact row849.down
  · exact row850.down
  · exact row851.down
  · exact row852.down
  · exact row853.down
  · exact row854.down
  · exact row855.down
  · exact row856.down
  · exact row857.down
  · exact row858.down
  · exact row859.down
  · exact row860.down
  · exact row861.down
  · exact row862.down
  · exact row863.down
  · exact row864.down
  · exact row865.down
  · exact row866.down
  · exact row867.down
  · exact row868.down
  · exact row869.down
  · exact row870.down
  · exact row871.down
  · exact row872.down
  · exact row873.down
  · exact row874.down
  · exact row875.down
  · exact row876.down
  · exact row877.down
  · exact row878.down
  · exact row879.down
  · exact row880.down
  · exact row881.down
  · exact row882.down
  · exact row883.down
  · exact row884.down
  · exact row885.down
  · exact row886.down
  · exact row887.down
  · exact row888.down
  · exact row889.down
  · exact row890.down
  · exact row891.down
  · exact row892.down
  · exact row893.down
  · exact row894.down
  · exact row895.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row896 : PLift (PatternRowOK 896) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row897 : PLift (PatternRowOK 897) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row898 : PLift (PatternRowOK 898) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row899 : PLift (PatternRowOK 899) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row900 : PLift (PatternRowOK 900) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row901 : PLift (PatternRowOK 901) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row902 : PLift (PatternRowOK 902) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row903 : PLift (PatternRowOK 903) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row904 : PLift (PatternRowOK 904) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row905 : PLift (PatternRowOK 905) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row906 : PLift (PatternRowOK 906) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row907 : PLift (PatternRowOK 907) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row908 : PLift (PatternRowOK 908) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row909 : PLift (PatternRowOK 909) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row910 : PLift (PatternRowOK 910) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row911 : PLift (PatternRowOK 911) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row912 : PLift (PatternRowOK 912) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row913 : PLift (PatternRowOK 913) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row914 : PLift (PatternRowOK 914) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row915 : PLift (PatternRowOK 915) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row916 : PLift (PatternRowOK 916) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row917 : PLift (PatternRowOK 917) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row918 : PLift (PatternRowOK 918) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row919 : PLift (PatternRowOK 919) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row920 : PLift (PatternRowOK 920) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row921 : PLift (PatternRowOK 921) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row922 : PLift (PatternRowOK 922) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row923 : PLift (PatternRowOK 923) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row924 : PLift (PatternRowOK 924) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row925 : PLift (PatternRowOK 925) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row926 : PLift (PatternRowOK 926) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row927 : PLift (PatternRowOK 927) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row928 : PLift (PatternRowOK 928) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row929 : PLift (PatternRowOK 929) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row930 : PLift (PatternRowOK 930) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row931 : PLift (PatternRowOK 931) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row932 : PLift (PatternRowOK 932) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row933 : PLift (PatternRowOK 933) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row934 : PLift (PatternRowOK 934) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row935 : PLift (PatternRowOK 935) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row936 : PLift (PatternRowOK 936) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row937 : PLift (PatternRowOK 937) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row938 : PLift (PatternRowOK 938) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row939 : PLift (PatternRowOK 939) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row940 : PLift (PatternRowOK 940) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row941 : PLift (PatternRowOK 941) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row942 : PLift (PatternRowOK 942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row943 : PLift (PatternRowOK 943) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row944 : PLift (PatternRowOK 944) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row945 : PLift (PatternRowOK 945) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row946 : PLift (PatternRowOK 946) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row947 : PLift (PatternRowOK 947) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row948 : PLift (PatternRowOK 948) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row949 : PLift (PatternRowOK 949) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row950 : PLift (PatternRowOK 950) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row951 : PLift (PatternRowOK 951) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row952 : PLift (PatternRowOK 952) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row953 : PLift (PatternRowOK 953) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row954 : PLift (PatternRowOK 954) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row955 : PLift (PatternRowOK 955) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row956 : PLift (PatternRowOK 956) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row957 : PLift (PatternRowOK 957) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row958 : PLift (PatternRowOK 958) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row959 : PLift (PatternRowOK 959) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows14 {d : ℕ} (hL : 896 ≤ d) (hU : d ≤ 959) : PatternRowOK d := by
  interval_cases d
  · exact row896.down
  · exact row897.down
  · exact row898.down
  · exact row899.down
  · exact row900.down
  · exact row901.down
  · exact row902.down
  · exact row903.down
  · exact row904.down
  · exact row905.down
  · exact row906.down
  · exact row907.down
  · exact row908.down
  · exact row909.down
  · exact row910.down
  · exact row911.down
  · exact row912.down
  · exact row913.down
  · exact row914.down
  · exact row915.down
  · exact row916.down
  · exact row917.down
  · exact row918.down
  · exact row919.down
  · exact row920.down
  · exact row921.down
  · exact row922.down
  · exact row923.down
  · exact row924.down
  · exact row925.down
  · exact row926.down
  · exact row927.down
  · exact row928.down
  · exact row929.down
  · exact row930.down
  · exact row931.down
  · exact row932.down
  · exact row933.down
  · exact row934.down
  · exact row935.down
  · exact row936.down
  · exact row937.down
  · exact row938.down
  · exact row939.down
  · exact row940.down
  · exact row941.down
  · exact row942.down
  · exact row943.down
  · exact row944.down
  · exact row945.down
  · exact row946.down
  · exact row947.down
  · exact row948.down
  · exact row949.down
  · exact row950.down
  · exact row951.down
  · exact row952.down
  · exact row953.down
  · exact row954.down
  · exact row955.down
  · exact row956.down
  · exact row957.down
  · exact row958.down
  · exact row959.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row960 : PLift (PatternRowOK 960) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row961 : PLift (PatternRowOK 961) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row962 : PLift (PatternRowOK 962) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row963 : PLift (PatternRowOK 963) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row964 : PLift (PatternRowOK 964) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row965 : PLift (PatternRowOK 965) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row966 : PLift (PatternRowOK 966) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row967 : PLift (PatternRowOK 967) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row968 : PLift (PatternRowOK 968) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row969 : PLift (PatternRowOK 969) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row970 : PLift (PatternRowOK 970) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row971 : PLift (PatternRowOK 971) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row972 : PLift (PatternRowOK 972) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row973 : PLift (PatternRowOK 973) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row974 : PLift (PatternRowOK 974) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row975 : PLift (PatternRowOK 975) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row976 : PLift (PatternRowOK 976) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row977 : PLift (PatternRowOK 977) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row978 : PLift (PatternRowOK 978) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row979 : PLift (PatternRowOK 979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row980 : PLift (PatternRowOK 980) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row981 : PLift (PatternRowOK 981) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row982 : PLift (PatternRowOK 982) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row983 : PLift (PatternRowOK 983) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row984 : PLift (PatternRowOK 984) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row985 : PLift (PatternRowOK 985) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row986 : PLift (PatternRowOK 986) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row987 : PLift (PatternRowOK 987) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row988 : PLift (PatternRowOK 988) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row989 : PLift (PatternRowOK 989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row990 : PLift (PatternRowOK 990) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row991 : PLift (PatternRowOK 991) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row992 : PLift (PatternRowOK 992) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row993 : PLift (PatternRowOK 993) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row994 : PLift (PatternRowOK 994) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row995 : PLift (PatternRowOK 995) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row996 : PLift (PatternRowOK 996) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row997 : PLift (PatternRowOK 997) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row998 : PLift (PatternRowOK 998) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row999 : PLift (PatternRowOK 999) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1000 : PLift (PatternRowOK 1000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1001 : PLift (PatternRowOK 1001) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1002 : PLift (PatternRowOK 1002) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1003 : PLift (PatternRowOK 1003) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1004 : PLift (PatternRowOK 1004) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1005 : PLift (PatternRowOK 1005) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def row1006 : PLift (PatternRowOK 1006) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRows15 {d : ℕ} (hL : 960 ≤ d) (hU : d ≤ 1006) : PatternRowOK d := by
  interval_cases d
  · exact row960.down
  · exact row961.down
  · exact row962.down
  · exact row963.down
  · exact row964.down
  · exact row965.down
  · exact row966.down
  · exact row967.down
  · exact row968.down
  · exact row969.down
  · exact row970.down
  · exact row971.down
  · exact row972.down
  · exact row973.down
  · exact row974.down
  · exact row975.down
  · exact row976.down
  · exact row977.down
  · exact row978.down
  · exact row979.down
  · exact row980.down
  · exact row981.down
  · exact row982.down
  · exact row983.down
  · exact row984.down
  · exact row985.down
  · exact row986.down
  · exact row987.down
  · exact row988.down
  · exact row989.down
  · exact row990.down
  · exact row991.down
  · exact row992.down
  · exact row993.down
  · exact row994.down
  · exact row995.down
  · exact row996.down
  · exact row997.down
  · exact row998.down
  · exact row999.down
  · exact row1000.down
  · exact row1001.down
  · exact row1002.down
  · exact row1003.down
  · exact row1004.down
  · exact row1005.down
  · exact row1006.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternRow_correct {d : ℕ} (h : d ≤ 1006) : PatternRowOK d := by
  by_cases h512 : d < 512
  · by_cases h256 : d < 256
    · by_cases h128 : d < 128
      · by_cases h64 : d < 64
        · exact patternRows00 (by omega) (by omega)
        · exact patternRows01 (by omega) (by omega)
      · by_cases h192 : d < 192
        · exact patternRows02 (by omega) (by omega)
        · exact patternRows03 (by omega) (by omega)
    · by_cases h384 : d < 384
      · by_cases h320 : d < 320
        · exact patternRows04 (by omega) (by omega)
        · exact patternRows05 (by omega) (by omega)
      · by_cases h448 : d < 448
        · exact patternRows06 (by omega) (by omega)
        · exact patternRows07 (by omega) (by omega)
  · by_cases h768 : d < 768
    · by_cases h640 : d < 640
      · by_cases h576 : d < 576
        · exact patternRows08 (by omega) (by omega)
        · exact patternRows09 (by omega) (by omega)
      · by_cases h704 : d < 704
        · exact patternRows10 (by omega) (by omega)
        · exact patternRows11 (by omega) (by omega)
    · by_cases h896 : d < 896
      · by_cases h832 : d < 832
        · exact patternRows12 (by omega) (by omega)
        · exact patternRows13 (by omega) (by omega)
      · by_cases h960 : d < 960
        · exact patternRows14 (by omega) (by omega)
        · exact patternRows15 (by omega) (by omega)

end OMA.GoldbachMainTerm



/- Arithmetic conditions for one interval of cutoffs and one set of small common prime factors. -/
namespace OMA.GoldbachMainTerm
open Finset

def patternWeight (L d : ℕ) : ℤ :=
  if d ≤ L then (patternRow d).1 else min (patternRow d).1 0

def patternOwner (d : ℕ) := (patternRow d).2.1

def patternBase (L U b : ℕ) : ℤ :=
  ∑ d ∈ Icc 1 U, if d.Coprime b then patternWeight L d else 0

def patternColumn (L U b p : ℕ) : ℤ := primeColumn (patternWeight L) patternOwner b U p

def patternColumnsOK (L U b : ℕ) (M : ℤ) : Bool :=
  (List.range (U+1)).all (fun p => if 17 ≤ p ∧ (patternRow p).2.2 = true then
    decide (patternColumn L U b p ≤ M) else true)

def RegionOK (L U b K : ℕ) (M : ℤ) : Prop :=
  0 ≤ M ∧
  ((U+1)^8 ≤ (b*17*19^K)^3 ∨ 100000000 < b*17*19^K) ∧
  160000 + K*M < patternBase L U b ∧ patternColumnsOK L U b M = true

instance (L U b K : ℕ) (M : ℤ) : Decidable (RegionOK L U b K M) := by
  unfold RegionOK
  infer_instance

end OMA.GoldbachMainTerm


/- Reflected column and base-sum conditions for a fixed cutoff interval. -/
namespace OMA.GoldbachMainTerm
open Finset

lemma patternWeight_eq {d : ℕ} (hd : d ≤ 1006) (L : ℕ) : patternWeight L d = bandCoeff L d := by
  simp [patternWeight,bandCoeff,(patternRow_correct hd).1]

lemma patternColumn_eq {U : ℕ} (hU : U ≤ 1006) (L b p : ℕ) (hp : 0 < p) :
    patternColumn L U b p =
    ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b), divisorCharge (bandCoeff L d) d (patternOwner d) p := by
  have ho : ∀ d ∈ Icc 1 U, patternOwner d ∣ d := fun d hd =>
    (patternRow_correct ((mem_Icc.mp hd).2.trans hU)).2.1
  rw [patternColumn, ← primeColumn_eq _ _ _ _ _ hp ho]
  apply sum_congr rfl
  intro d hd
  rw [patternWeight_eq (((mem_Icc.mp (mem_filter.mp hd).1).2).trans hU)]

theorem region_certifies {n L U b K : ℕ} {M : ℤ} (hn : 0 < n) (hn' : n ≤ 100000000)
    (hL : L ≤ mainCut n) (hU : mainCut n ≤ U) (hmax : U ≤ 1006) (hb : b = n.gcd 30030)
    (h : RegionOK L U b K M) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  obtain ⟨hM,hsize,hbase,hcols⟩ := h
  have hbdiv : b ∣ n := hb ▸ Nat.gcd_dvd_left n _
  have hsize' : n < b*17*19^K := by
    rcases hsize with h | h
    · have h0 := cutoff_controls_input hn
      change n^3 < (mainCut n+1)^8 at h0
      have h1 : (mainCut n+1)^8 ≤ (U+1)^8 := by gcongr
      by_contra! hbad
      have h2 : (b*17*19^K)^3 ≤ n^3 := by gcongr
      omega
    · omega
  have hsq : Squarefree b := by
    have h3 : Squarefree 30030 := by decide +kernel
    exact Squarefree.squarefree_of_dvd (hb ▸ Nat.gcd_dvd_right n _) h3
  have hmin : ∀ p ∈ n.primeFactors \ b.primeFactors, 17 ≤ p := by
    rw [hb]
    exact residual_ge_seventeen
  apply main_term_of_band hn hbdiv hL hU patternOwner (fun d hd =>
    (patternRow_correct ((mem_Icc.mp hd).2.trans hmax)).2.1) M hM
    (residual_count_refined hn hbdiv hsq hmin hsize')
  · intro p hp
    have hp17 := hmin p hp
    rw [← patternColumn_eq hmax L b p (by omega)]
    by_cases hpU : p ≤ U
    · have hprime := (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
      have hpidx : p ∈ List.range (U+1) := List.mem_range.mpr (by omega)
      have hcol := List.all_eq_true.mp hcols p hpidx
      simpa [hp17,(patternRow_correct (hpU.trans hmax)).2.2,hprime] using hcol
    · simpa [patternColumn,primeColumn,Nat.div_eq_of_lt (by omega : U < p)] using hM
  · change 160000 + (K : ℤ)*M < _
    unfold patternBase at hbase
    rw [← sum_filter] at hbase
    convert hbase using 2 with d hd
    exact (patternWeight_eq ((mem_Icc.mp (mem_filter.mp hd).1).2.trans hmax) L).symm

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_2 : PLift (RegionOK 58 64 2 3 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_6 : PLift (RegionOK 58 64 6 3 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_10 : PLift (RegionOK 58 64 10 3 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_14 : PLift (RegionOK 58 64 14 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_22 : PLift (RegionOK 58 64 22 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_26 : PLift (RegionOK 58 64 26 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_30 : PLift (RegionOK 58 64 30 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_42 : PLift (RegionOK 58 64 42 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_66 : PLift (RegionOK 58 64 66 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_70 : PLift (RegionOK 58 64 70 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_78 : PLift (RegionOK 58 64 78 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_110 : PLift (RegionOK 58 64 110 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_130 : PLift (RegionOK 58 64 130 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_154 : PLift (RegionOK 58 64 154 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_182 : PLift (RegionOK 58 64 182 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_210 : PLift (RegionOK 58 64 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_286 : PLift (RegionOK 58 64 286 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_330 : PLift (RegionOK 58 64 330 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_390 : PLift (RegionOK 58 64 390 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_462 : PLift (RegionOK 58 64 462 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_546 : PLift (RegionOK 58 64 546 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_770 : PLift (RegionOK 58 64 770 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_858 : PLift (RegionOK 58 64 858 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_910 : PLift (RegionOK 58 64 910 1 22683) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_1430 : PLift (RegionOK 58 64 1430 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_2002 : PLift (RegionOK 58 64 2002 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_2310 : PLift (RegionOK 58 64 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_2730 : PLift (RegionOK 58 64 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_4290 : PLift (RegionOK 58 64 4290 0 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_6006 : PLift (RegionOK 58 64 6006 0 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_10010 : PLift (RegionOK 58 64 10010 0 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard00_30030 : PLift (RegionOK 58 64 30030 0 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_2 : PLift (RegionOK 65 76 2 3 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_6 : PLift (RegionOK 65 76 6 3 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_10 : PLift (RegionOK 65 76 10 3 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_14 : PLift (RegionOK 65 76 14 3 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_22 : PLift (RegionOK 65 76 22 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_26 : PLift (RegionOK 65 76 26 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_30 : PLift (RegionOK 65 76 30 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_42 : PLift (RegionOK 65 76 42 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_66 : PLift (RegionOK 65 76 66 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_70 : PLift (RegionOK 65 76 70 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_78 : PLift (RegionOK 65 76 78 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_110 : PLift (RegionOK 65 76 110 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_130 : PLift (RegionOK 65 76 130 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_154 : PLift (RegionOK 65 76 154 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_182 : PLift (RegionOK 65 76 182 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_210 : PLift (RegionOK 65 76 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_286 : PLift (RegionOK 65 76 286 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_330 : PLift (RegionOK 65 76 330 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_390 : PLift (RegionOK 65 76 390 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_462 : PLift (RegionOK 65 76 462 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_546 : PLift (RegionOK 65 76 546 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_770 : PLift (RegionOK 65 76 770 1 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_858 : PLift (RegionOK 65 76 858 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_910 : PLift (RegionOK 65 76 910 1 19060) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_1430 : PLift (RegionOK 65 76 1430 1 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_2002 : PLift (RegionOK 65 76 2002 1 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_2310 : PLift (RegionOK 65 76 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_2730 : PLift (RegionOK 65 76 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_4290 : PLift (RegionOK 65 76 4290 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_6006 : PLift (RegionOK 65 76 6006 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_10010 : PLift (RegionOK 65 76 10010 0 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard01_30030 : PLift (RegionOK 65 76 30030 0 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_2 : PLift (RegionOK 77 90 2 3 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_6 : PLift (RegionOK 77 90 6 3 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_10 : PLift (RegionOK 77 90 10 3 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_14 : PLift (RegionOK 77 90 14 3 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_22 : PLift (RegionOK 77 90 22 3 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_26 : PLift (RegionOK 77 90 26 3 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_30 : PLift (RegionOK 77 90 30 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_42 : PLift (RegionOK 77 90 42 2 25798) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_66 : PLift (RegionOK 77 90 66 2 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_70 : PLift (RegionOK 77 90 70 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_78 : PLift (RegionOK 77 90 78 2 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_110 : PLift (RegionOK 77 90 110 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_130 : PLift (RegionOK 77 90 130 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_154 : PLift (RegionOK 77 90 154 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_182 : PLift (RegionOK 77 90 182 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_210 : PLift (RegionOK 77 90 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_286 : PLift (RegionOK 77 90 286 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_330 : PLift (RegionOK 77 90 330 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_390 : PLift (RegionOK 77 90 390 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_462 : PLift (RegionOK 77 90 462 2 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_546 : PLift (RegionOK 77 90 546 1 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_770 : PLift (RegionOK 77 90 770 1 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_858 : PLift (RegionOK 77 90 858 1 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_910 : PLift (RegionOK 77 90 910 1 18251) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_1430 : PLift (RegionOK 77 90 1430 1 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_2002 : PLift (RegionOK 77 90 2002 1 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_2310 : PLift (RegionOK 77 90 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_2730 : PLift (RegionOK 77 90 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_4290 : PLift (RegionOK 77 90 4290 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_6006 : PLift (RegionOK 77 90 6006 1 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_10010 : PLift (RegionOK 77 90 10010 0 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard02_30030 : PLift (RegionOK 77 90 30030 0 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_2 : PLift (RegionOK 91 102 2 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_6 : PLift (RegionOK 91 102 6 3 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_10 : PLift (RegionOK 91 102 10 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_14 : PLift (RegionOK 91 102 14 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_22 : PLift (RegionOK 91 102 22 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_26 : PLift (RegionOK 91 102 26 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_30 : PLift (RegionOK 91 102 30 3 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_42 : PLift (RegionOK 91 102 42 2 22683) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_66 : PLift (RegionOK 91 102 66 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_70 : PLift (RegionOK 91 102 70 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_78 : PLift (RegionOK 91 102 78 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_110 : PLift (RegionOK 91 102 110 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_130 : PLift (RegionOK 91 102 130 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_154 : PLift (RegionOK 91 102 154 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_182 : PLift (RegionOK 91 102 182 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_210 : PLift (RegionOK 91 102 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_286 : PLift (RegionOK 91 102 286 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_330 : PLift (RegionOK 91 102 330 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_390 : PLift (RegionOK 91 102 390 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_462 : PLift (RegionOK 91 102 462 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_546 : PLift (RegionOK 91 102 546 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_770 : PLift (RegionOK 91 102 770 1 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_858 : PLift (RegionOK 91 102 858 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_910 : PLift (RegionOK 91 102 910 1 15979) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_1430 : PLift (RegionOK 91 102 1430 1 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_2002 : PLift (RegionOK 91 102 2002 1 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_2310 : PLift (RegionOK 91 102 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_2730 : PLift (RegionOK 91 102 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_4290 : PLift (RegionOK 91 102 4290 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_6006 : PLift (RegionOK 91 102 6006 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_10010 : PLift (RegionOK 91 102 10010 1 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard03_30030 : PLift (RegionOK 91 102 30030 0 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_2 : PLift (RegionOK 103 114 2 4 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_6 : PLift (RegionOK 103 114 6 3 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_10 : PLift (RegionOK 103 114 10 3 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_14 : PLift (RegionOK 103 114 14 3 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_22 : PLift (RegionOK 103 114 22 3 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_26 : PLift (RegionOK 103 114 26 3 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_30 : PLift (RegionOK 103 114 30 3 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_42 : PLift (RegionOK 103 114 42 3 22683) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_66 : PLift (RegionOK 103 114 66 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_70 : PLift (RegionOK 103 114 70 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_78 : PLift (RegionOK 103 114 78 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_110 : PLift (RegionOK 103 114 110 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_130 : PLift (RegionOK 103 114 130 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_154 : PLift (RegionOK 103 114 154 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_182 : PLift (RegionOK 103 114 182 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_210 : PLift (RegionOK 103 114 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_286 : PLift (RegionOK 103 114 286 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_330 : PLift (RegionOK 103 114 330 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_390 : PLift (RegionOK 103 114 390 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_462 : PLift (RegionOK 103 114 462 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_546 : PLift (RegionOK 103 114 546 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_770 : PLift (RegionOK 103 114 770 2 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_858 : PLift (RegionOK 103 114 858 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_910 : PLift (RegionOK 103 114 910 2 14728) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_1430 : PLift (RegionOK 103 114 1430 1 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_2002 : PLift (RegionOK 103 114 2002 1 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_2310 : PLift (RegionOK 103 114 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_2730 : PLift (RegionOK 103 114 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_4290 : PLift (RegionOK 103 114 4290 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_6006 : PLift (RegionOK 103 114 6006 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_10010 : PLift (RegionOK 103 114 10010 1 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard04_30030 : PLift (RegionOK 103 114 30030 0 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_2 : PLift (RegionOK 115 140 2 4 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_6 : PLift (RegionOK 115 140 6 3 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_10 : PLift (RegionOK 115 140 10 3 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_14 : PLift (RegionOK 115 140 14 3 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_22 : PLift (RegionOK 115 140 22 3 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_26 : PLift (RegionOK 115 140 26 3 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_30 : PLift (RegionOK 115 140 30 3 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_42 : PLift (RegionOK 115 140 42 3 19060) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_66 : PLift (RegionOK 115 140 66 3 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_70 : PLift (RegionOK 115 140 70 3 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_78 : PLift (RegionOK 115 140 78 3 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_110 : PLift (RegionOK 115 140 110 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_130 : PLift (RegionOK 115 140 130 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_154 : PLift (RegionOK 115 140 154 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_182 : PLift (RegionOK 115 140 182 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_210 : PLift (RegionOK 115 140 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_286 : PLift (RegionOK 115 140 286 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_330 : PLift (RegionOK 115 140 330 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_390 : PLift (RegionOK 115 140 390 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_462 : PLift (RegionOK 115 140 462 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_546 : PLift (RegionOK 115 140 546 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_770 : PLift (RegionOK 115 140 770 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_858 : PLift (RegionOK 115 140 858 2 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_910 : PLift (RegionOK 115 140 910 2 13259) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_1430 : PLift (RegionOK 115 140 1430 2 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_2002 : PLift (RegionOK 115 140 2002 1 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_2310 : PLift (RegionOK 115 140 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_2730 : PLift (RegionOK 115 140 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_4290 : PLift (RegionOK 115 140 4290 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_6006 : PLift (RegionOK 115 140 6006 1 19060) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_10010 : PLift (RegionOK 115 140 10010 1 13259) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard05_30030 : PLift (RegionOK 115 140 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_2 : PLift (RegionOK 141 158 2 4 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_6 : PLift (RegionOK 141 158 6 4 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_10 : PLift (RegionOK 141 158 10 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_14 : PLift (RegionOK 141 158 14 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_22 : PLift (RegionOK 141 158 22 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_26 : PLift (RegionOK 141 158 26 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_30 : PLift (RegionOK 141 158 30 3 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_42 : PLift (RegionOK 141 158 42 3 17000) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_66 : PLift (RegionOK 141 158 66 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_70 : PLift (RegionOK 141 158 70 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_78 : PLift (RegionOK 141 158 78 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_110 : PLift (RegionOK 141 158 110 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_130 : PLift (RegionOK 141 158 130 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_154 : PLift (RegionOK 141 158 154 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_182 : PLift (RegionOK 141 158 182 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_210 : PLift (RegionOK 141 158 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_286 : PLift (RegionOK 141 158 286 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_330 : PLift (RegionOK 141 158 330 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_390 : PLift (RegionOK 141 158 390 2 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_462 : PLift (RegionOK 141 158 462 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_546 : PLift (RegionOK 141 158 546 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_770 : PLift (RegionOK 141 158 770 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_858 : PLift (RegionOK 141 158 858 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_910 : PLift (RegionOK 141 158 910 2 12129) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_1430 : PLift (RegionOK 141 158 1430 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_2002 : PLift (RegionOK 141 158 2002 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_2310 : PLift (RegionOK 141 158 2310 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_2730 : PLift (RegionOK 141 158 2730 1 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_4290 : PLift (RegionOK 141 158 4290 1 22683) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_6006 : PLift (RegionOK 141 158 6006 1 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_10010 : PLift (RegionOK 141 158 10010 1 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard06_30030 : PLift (RegionOK 141 158 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_2 : PLift (RegionOK 159 182 2 4 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_6 : PLift (RegionOK 159 182 6 4 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_10 : PLift (RegionOK 159 182 10 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_14 : PLift (RegionOK 159 182 14 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_22 : PLift (RegionOK 159 182 22 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_26 : PLift (RegionOK 159 182 26 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_30 : PLift (RegionOK 159 182 30 3 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_42 : PLift (RegionOK 159 182 42 3 17000) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_66 : PLift (RegionOK 159 182 66 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_70 : PLift (RegionOK 159 182 70 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_78 : PLift (RegionOK 159 182 78 3 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_110 : PLift (RegionOK 159 182 110 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_130 : PLift (RegionOK 159 182 130 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_154 : PLift (RegionOK 159 182 154 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_182 : PLift (RegionOK 159 182 182 2 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_210 : PLift (RegionOK 159 182 210 2 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_286 : PLift (RegionOK 159 182 286 2 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_330 : PLift (RegionOK 159 182 330 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_390 : PLift (RegionOK 159 182 390 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_462 : PLift (RegionOK 159 182 462 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_546 : PLift (RegionOK 159 182 546 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_770 : PLift (RegionOK 159 182 770 2 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_858 : PLift (RegionOK 159 182 858 2 15979) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_910 : PLift (RegionOK 159 182 910 2 10858) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_1430 : PLift (RegionOK 159 182 1430 2 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_2002 : PLift (RegionOK 159 182 2002 2 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_2310 : PLift (RegionOK 159 182 2310 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_2730 : PLift (RegionOK 159 182 2730 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_4290 : PLift (RegionOK 159 182 4290 1 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_6006 : PLift (RegionOK 159 182 6006 1 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_10010 : PLift (RegionOK 159 182 10010 1 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard07_30030 : PLift (RegionOK 159 182 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_2 : PLift (RegionOK 183 212 2 4 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_6 : PLift (RegionOK 183 212 6 4 14192) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_10 : PLift (RegionOK 183 212 10 4 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_14 : PLift (RegionOK 183 212 14 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_22 : PLift (RegionOK 183 212 22 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_26 : PLift (RegionOK 183 212 26 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_30 : PLift (RegionOK 183 212 30 3 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_42 : PLift (RegionOK 183 212 42 3 14192) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_66 : PLift (RegionOK 183 212 66 3 14192) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_70 : PLift (RegionOK 183 212 70 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_78 : PLift (RegionOK 183 212 78 3 14192) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_110 : PLift (RegionOK 183 212 110 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_130 : PLift (RegionOK 183 212 130 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_154 : PLift (RegionOK 183 212 154 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_182 : PLift (RegionOK 183 212 182 3 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_210 : PLift (RegionOK 183 212 210 3 22914) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_286 : PLift (RegionOK 183 212 286 2 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_330 : PLift (RegionOK 183 212 330 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_390 : PLift (RegionOK 183 212 390 2 18251) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_462 : PLift (RegionOK 183 212 462 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_546 : PLift (RegionOK 183 212 546 2 14192) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_770 : PLift (RegionOK 183 212 770 2 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_858 : PLift (RegionOK 183 212 858 2 14192) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_910 : PLift (RegionOK 183 212 910 2 9703) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_1430 : PLift (RegionOK 183 212 1430 2 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_2002 : PLift (RegionOK 183 212 2002 2 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_2310 : PLift (RegionOK 183 212 2310 2 28157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_2730 : PLift (RegionOK 183 212 2730 2 22914) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_4290 : PLift (RegionOK 183 212 4290 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_6006 : PLift (RegionOK 183 212 6006 1 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_10010 : PLift (RegionOK 183 212 10010 1 9703) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard08_30030 : PLift (RegionOK 183 212 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_2 : PLift (RegionOK 213 236 2 4 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_6 : PLift (RegionOK 213 236 6 4 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_10 : PLift (RegionOK 213 236 10 4 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_14 : PLift (RegionOK 213 236 14 4 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_22 : PLift (RegionOK 213 236 22 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_26 : PLift (RegionOK 213 236 26 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_30 : PLift (RegionOK 213 236 30 3 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_42 : PLift (RegionOK 213 236 42 3 14017) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_66 : PLift (RegionOK 213 236 66 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_70 : PLift (RegionOK 213 236 70 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_78 : PLift (RegionOK 213 236 78 3 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_110 : PLift (RegionOK 213 236 110 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_130 : PLift (RegionOK 213 236 130 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_154 : PLift (RegionOK 213 236 154 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_182 : PLift (RegionOK 213 236 182 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_210 : PLift (RegionOK 213 236 210 3 22683) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_286 : PLift (RegionOK 213 236 286 3 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_330 : PLift (RegionOK 213 236 330 3 18545) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_390 : PLift (RegionOK 213 236 390 2 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_462 : PLift (RegionOK 213 236 462 2 15592) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_546 : PLift (RegionOK 213 236 546 2 14017) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_770 : PLift (RegionOK 213 236 770 2 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_858 : PLift (RegionOK 213 236 858 2 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_910 : PLift (RegionOK 213 236 910 2 8885) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_1430 : PLift (RegionOK 213 236 1430 2 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_2002 : PLift (RegionOK 213 236 2002 2 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_2310 : PLift (RegionOK 213 236 2310 2 25798) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_2730 : PLift (RegionOK 213 236 2730 2 22914) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_4290 : PLift (RegionOK 213 236 4290 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_6006 : PLift (RegionOK 213 236 6006 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_10010 : PLift (RegionOK 213 236 10010 1 8885) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard09_30030 : PLift (RegionOK 213 236 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_2 : PLift (RegionOK 237 266 2 4 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_6 : PLift (RegionOK 237 266 6 4 11233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_10 : PLift (RegionOK 237 266 10 4 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_14 : PLift (RegionOK 237 266 14 4 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_22 : PLift (RegionOK 237 266 22 4 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_26 : PLift (RegionOK 237 266 26 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_30 : PLift (RegionOK 237 266 30 3 14728) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_42 : PLift (RegionOK 237 266 42 3 11942) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_66 : PLift (RegionOK 237 266 66 3 11233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_70 : PLift (RegionOK 237 266 70 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_78 : PLift (RegionOK 237 266 78 3 11233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_110 : PLift (RegionOK 237 266 110 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_130 : PLift (RegionOK 237 266 130 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_154 : PLift (RegionOK 237 266 154 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_182 : PLift (RegionOK 237 266 182 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_210 : PLift (RegionOK 237 266 210 3 19060) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_286 : PLift (RegionOK 237 266 286 3 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_330 : PLift (RegionOK 237 266 330 3 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_390 : PLift (RegionOK 237 266 390 3 14898) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_462 : PLift (RegionOK 237 266 462 3 14017) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_546 : PLift (RegionOK 237 266 546 2 11942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_770 : PLift (RegionOK 237 266 770 2 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_858 : PLift (RegionOK 237 266 858 2 11233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_910 : PLift (RegionOK 237 266 910 2 8112) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_1430 : PLift (RegionOK 237 266 1430 2 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_2002 : PLift (RegionOK 237 266 2002 2 8112) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_2310 : PLift (RegionOK 237 266 2310 2 23643) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_2730 : PLift (RegionOK 237 266 2730 2 22914) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_4290 : PLift (RegionOK 237 266 4290 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_6006 : PLift (RegionOK 237 266 6006 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_10010 : PLift (RegionOK 237 266 10010 1 8444) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard10_30030 : PLift (RegionOK 237 266 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_2 : PLift (RegionOK 267 302 2 4 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_6 : PLift (RegionOK 267 302 6 4 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_10 : PLift (RegionOK 267 302 10 4 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_14 : PLift (RegionOK 267 302 14 4 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_22 : PLift (RegionOK 267 302 22 4 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_26 : PLift (RegionOK 267 302 26 4 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_30 : PLift (RegionOK 267 302 30 4 13984) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_42 : PLift (RegionOK 267 302 42 3 11942) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_66 : PLift (RegionOK 267 302 66 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_70 : PLift (RegionOK 267 302 70 3 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_78 : PLift (RegionOK 267 302 78 3 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_110 : PLift (RegionOK 267 302 110 3 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_130 : PLift (RegionOK 267 302 130 3 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_154 : PLift (RegionOK 267 302 154 3 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_182 : PLift (RegionOK 267 302 182 3 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_210 : PLift (RegionOK 267 302 210 3 19060) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_286 : PLift (RegionOK 267 302 286 3 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_330 : PLift (RegionOK 267 302 330 3 15627) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_390 : PLift (RegionOK 267 302 390 3 14898) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_462 : PLift (RegionOK 267 302 462 3 12486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_546 : PLift (RegionOK 267 302 546 3 11942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_770 : PLift (RegionOK 267 302 770 2 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_858 : PLift (RegionOK 267 302 858 2 10858) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_910 : PLift (RegionOK 267 302 910 2 7346) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_1430 : PLift (RegionOK 267 302 1430 2 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_2002 : PLift (RegionOK 267 302 2002 2 7346) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_2310 : PLift (RegionOK 267 302 2310 2 23643) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_2730 : PLift (RegionOK 267 302 2730 2 22914) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_4290 : PLift (RegionOK 267 302 4290 2 20141) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_6006 : PLift (RegionOK 267 302 6006 2 17000) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_10010 : PLift (RegionOK 267 302 10010 2 8444) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard11_30030 : PLift (RegionOK 267 302 30030 1 28157) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_2 : PLift (RegionOK 303 328 2 5 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_6 : PLift (RegionOK 303 328 6 4 10186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_10 : PLift (RegionOK 303 328 10 4 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_14 : PLift (RegionOK 303 328 14 4 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_22 : PLift (RegionOK 303 328 22 4 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_26 : PLift (RegionOK 303 328 26 4 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_30 : PLift (RegionOK 303 328 30 4 13437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_42 : PLift (RegionOK 303 328 42 4 11492) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_66 : PLift (RegionOK 303 328 66 3 10186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_70 : PLift (RegionOK 303 328 70 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_78 : PLift (RegionOK 303 328 78 3 10186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_110 : PLift (RegionOK 303 328 110 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_130 : PLift (RegionOK 303 328 130 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_154 : PLift (RegionOK 303 328 154 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_182 : PLift (RegionOK 303 328 182 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_210 : PLift (RegionOK 303 328 210 3 18251) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_286 : PLift (RegionOK 303 328 286 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_330 : PLift (RegionOK 303 328 330 3 14437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_390 : PLift (RegionOK 303 328 390 3 13769) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_462 : PLift (RegionOK 303 328 462 3 11942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_546 : PLift (RegionOK 303 328 546 3 11492) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_770 : PLift (RegionOK 303 328 770 3 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_858 : PLift (RegionOK 303 328 858 2 10186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_910 : PLift (RegionOK 303 328 910 2 6745) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_1430 : PLift (RegionOK 303 328 1430 2 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_2002 : PLift (RegionOK 303 328 2002 2 6745) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_2310 : PLift (RegionOK 303 328 2310 2 21690) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_2730 : PLift (RegionOK 303 328 2730 2 21022) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_4290 : PLift (RegionOK 303 328 4290 2 18545) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_6006 : PLift (RegionOK 303 328 6006 2 15592) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_10010 : PLift (RegionOK 303 328 10010 2 7697) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard12_30030 : PLift (RegionOK 303 328 30030 1 25798) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_2 : PLift (RegionOK 329 364 2 5 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_6 : PLift (RegionOK 329 364 6 4 9530) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_10 : PLift (RegionOK 329 364 10 4 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_14 : PLift (RegionOK 329 364 14 4 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_22 : PLift (RegionOK 329 364 22 4 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_26 : PLift (RegionOK 329 364 26 4 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_30 : PLift (RegionOK 329 364 30 4 12129) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_42 : PLift (RegionOK 329 364 42 4 10154) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_66 : PLift (RegionOK 329 364 66 3 9530) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_70 : PLift (RegionOK 329 364 70 3 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_78 : PLift (RegionOK 329 364 78 3 9530) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_110 : PLift (RegionOK 329 364 110 3 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_130 : PLift (RegionOK 329 364 130 3 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_154 : PLift (RegionOK 329 364 154 3 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_182 : PLift (RegionOK 329 364 182 3 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_210 : PLift (RegionOK 329 364 210 3 16914) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_286 : PLift (RegionOK 329 364 286 3 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_330 : PLift (RegionOK 329 364 330 3 14437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_390 : PLift (RegionOK 329 364 390 3 13769) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_462 : PLift (RegionOK 329 364 462 3 11942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_546 : PLift (RegionOK 329 364 546 3 10816) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_770 : PLift (RegionOK 329 364 770 3 6186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_858 : PLift (RegionOK 329 364 858 3 9530) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_910 : PLift (RegionOK 329 364 910 3 6105) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_1430 : PLift (RegionOK 329 364 1430 2 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_2002 : PLift (RegionOK 329 364 2002 2 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_2310 : PLift (RegionOK 329 364 2310 2 21690) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_2730 : PLift (RegionOK 329 364 2730 2 21022) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_4290 : PLift (RegionOK 329 364 4290 2 18545) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_6006 : PLift (RegionOK 329 364 6006 2 15592) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_10010 : PLift (RegionOK 329 364 10010 2 7697) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard13_30030 : PLift (RegionOK 329 364 30030 1 25798) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_2 : PLift (RegionOK 365 410 2 5 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_6 : PLift (RegionOK 365 410 6 4 8621) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_10 : PLift (RegionOK 365 410 10 4 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_14 : PLift (RegionOK 365 410 14 4 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_22 : PLift (RegionOK 365 410 22 4 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_26 : PLift (RegionOK 365 410 26 4 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_30 : PLift (RegionOK 365 410 30 4 11233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_42 : PLift (RegionOK 365 410 42 4 9399) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_66 : PLift (RegionOK 365 410 66 4 8621) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_70 : PLift (RegionOK 365 410 70 4 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_78 : PLift (RegionOK 365 410 78 4 8621) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_110 : PLift (RegionOK 365 410 110 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_130 : PLift (RegionOK 365 410 130 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_154 : PLift (RegionOK 365 410 154 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_182 : PLift (RegionOK 365 410 182 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_210 : PLift (RegionOK 365 410 210 3 16914) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_286 : PLift (RegionOK 365 410 286 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_330 : PLift (RegionOK 365 410 330 3 14437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_390 : PLift (RegionOK 365 410 390 3 13769) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_462 : PLift (RegionOK 365 410 462 3 11484) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_546 : PLift (RegionOK 365 410 546 3 10816) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_770 : PLift (RegionOK 365 410 770 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_858 : PLift (RegionOK 365 410 858 3 8621) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_910 : PLift (RegionOK 365 410 910 3 5758) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_1430 : PLift (RegionOK 365 410 1430 3 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_2002 : PLift (RegionOK 365 410 2002 2 5758) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_2310 : PLift (RegionOK 365 410 2310 2 21690) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_2730 : PLift (RegionOK 365 410 2730 2 21022) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_4290 : PLift (RegionOK 365 410 4290 2 18545) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_6006 : PLift (RegionOK 365 410 6006 2 15592) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_10010 : PLift (RegionOK 365 410 10010 2 7697) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard14_30030 : PLift (RegionOK 365 410 30030 1 25798) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_2 : PLift (RegionOK 411 468 2 5 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_6 : PLift (RegionOK 411 468 6 4 7580) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_10 : PLift (RegionOK 411 468 10 4 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_14 : PLift (RegionOK 411 468 14 4 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_22 : PLift (RegionOK 411 468 22 4 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_26 : PLift (RegionOK 411 468 26 4 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_30 : PLift (RegionOK 411 468 30 4 10560) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_42 : PLift (RegionOK 411 468 42 4 9075) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_66 : PLift (RegionOK 411 468 66 4 7580) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_70 : PLift (RegionOK 411 468 70 4 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_78 : PLift (RegionOK 411 468 78 4 7580) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_110 : PLift (RegionOK 411 468 110 4 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_130 : PLift (RegionOK 411 468 130 3 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_154 : PLift (RegionOK 411 468 154 3 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_182 : PLift (RegionOK 411 468 182 3 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_210 : PLift (RegionOK 411 468 210 3 15182) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_286 : PLift (RegionOK 411 468 286 3 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_330 : PLift (RegionOK 411 468 330 3 13019) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_390 : PLift (RegionOK 411 468 390 3 12452) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_462 : PLift (RegionOK 411 468 462 3 10550) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_546 : PLift (RegionOK 411 468 546 3 9983) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_770 : PLift (RegionOK 411 468 770 3 5484) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_858 : PLift (RegionOK 411 468 858 3 7820) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_910 : PLift (RegionOK 411 468 910 3 5153) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_1430 : PLift (RegionOK 411 468 1430 3 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_2002 : PLift (RegionOK 411 468 2002 3 5153) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_2310 : PLift (RegionOK 411 468 2310 2 19221) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_2730 : PLift (RegionOK 411 468 2730 2 18649) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_4290 : PLift (RegionOK 411 468 4290 2 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_6006 : PLift (RegionOK 411 468 6006 2 14017) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_10010 : PLift (RegionOK 411 468 10010 2 7243) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard15_30030 : PLift (RegionOK 411 468 30030 2 23329) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_2 : PLift (RegionOK 469 536 2 5 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_6 : PLift (RegionOK 469 536 6 5 6931) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_10 : PLift (RegionOK 469 536 10 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_14 : PLift (RegionOK 469 536 14 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_22 : PLift (RegionOK 469 536 22 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_26 : PLift (RegionOK 469 536 26 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_30 : PLift (RegionOK 469 536 30 4 9085) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_42 : PLift (RegionOK 469 536 42 4 7829) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_66 : PLift (RegionOK 469 536 66 4 6931) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_70 : PLift (RegionOK 469 536 70 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_78 : PLift (RegionOK 469 536 78 4 6931) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_110 : PLift (RegionOK 469 536 110 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_130 : PLift (RegionOK 469 536 130 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_154 : PLift (RegionOK 469 536 154 4 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_182 : PLift (RegionOK 469 536 182 3 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_210 : PLift (RegionOK 469 536 210 3 15182) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_286 : PLift (RegionOK 469 536 286 3 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_330 : PLift (RegionOK 469 536 330 3 13019) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_390 : PLift (RegionOK 469 536 390 3 12452) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_462 : PLift (RegionOK 469 536 462 3 10550) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_546 : PLift (RegionOK 469 536 546 3 9983) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_770 : PLift (RegionOK 469 536 770 3 4866) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_858 : PLift (RegionOK 469 536 858 3 7820) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_910 : PLift (RegionOK 469 536 910 3 4633) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_1430 : PLift (RegionOK 469 536 1430 3 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_2002 : PLift (RegionOK 469 536 2002 3 4633) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_2310 : PLift (RegionOK 469 536 2310 3 19221) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_2730 : PLift (RegionOK 469 536 2730 3 18649) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_4290 : PLift (RegionOK 469 536 4290 2 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_6006 : PLift (RegionOK 469 536 6006 2 14017) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_10010 : PLift (RegionOK 469 536 10010 2 7243) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard16_30030 : PLift (RegionOK 469 536 30030 2 23329) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_2 : PLift (RegionOK 537 580 2 5 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_6 : PLift (RegionOK 537 580 6 5 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_10 : PLift (RegionOK 537 580 10 5 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_14 : PLift (RegionOK 537 580 14 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_22 : PLift (RegionOK 537 580 22 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_26 : PLift (RegionOK 537 580 26 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_30 : PLift (RegionOK 537 580 30 4 9085) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_42 : PLift (RegionOK 537 580 42 4 7829) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_66 : PLift (RegionOK 537 580 66 4 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_70 : PLift (RegionOK 537 580 70 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_78 : PLift (RegionOK 537 580 78 4 6105) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_110 : PLift (RegionOK 537 580 110 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_130 : PLift (RegionOK 537 580 130 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_154 : PLift (RegionOK 537 580 154 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_182 : PLift (RegionOK 537 580 182 4 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_210 : PLift (RegionOK 537 580 210 3 15182) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_286 : PLift (RegionOK 537 580 286 3 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_330 : PLift (RegionOK 537 580 330 3 13019) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_390 : PLift (RegionOK 537 580 390 3 12452) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_462 : PLift (RegionOK 537 580 462 3 10550) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_546 : PLift (RegionOK 537 580 546 3 9983) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_770 : PLift (RegionOK 537 580 770 3 4593) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_858 : PLift (RegionOK 537 580 858 3 7820) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_910 : PLift (RegionOK 537 580 910 3 4278) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_1430 : PLift (RegionOK 537 580 1430 3 4774) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_2002 : PLift (RegionOK 537 580 2002 3 4278) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_2310 : PLift (RegionOK 537 580 2310 3 19216) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_2730 : PLift (RegionOK 537 580 2730 3 18649) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_4290 : PLift (RegionOK 537 580 4290 2 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_6006 : PLift (RegionOK 537 580 6006 2 14017) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_10010 : PLift (RegionOK 537 580 10010 2 7243) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard17_30030 : PLift (RegionOK 537 580 30030 2 22683) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_2 : PLift (RegionOK 581 648 2 5 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_6 : PLift (RegionOK 581 648 6 5 5971) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_10 : PLift (RegionOK 581 648 10 5 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_14 : PLift (RegionOK 581 648 14 5 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_22 : PLift (RegionOK 581 648 22 4 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_26 : PLift (RegionOK 581 648 26 4 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_30 : PLift (RegionOK 581 648 30 4 8985) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_42 : PLift (RegionOK 581 648 42 4 7288) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_66 : PLift (RegionOK 581 648 66 4 5971) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_70 : PLift (RegionOK 581 648 70 4 4061) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_78 : PLift (RegionOK 581 648 78 4 5971) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_110 : PLift (RegionOK 581 648 110 4 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_130 : PLift (RegionOK 581 648 130 4 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_154 : PLift (RegionOK 581 648 154 4 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_182 : PLift (RegionOK 581 648 182 4 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_210 : PLift (RegionOK 581 648 210 4 15182) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_286 : PLift (RegionOK 581 648 286 3 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_330 : PLift (RegionOK 581 648 330 3 13019) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_390 : PLift (RegionOK 581 648 390 3 12452) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_462 : PLift (RegionOK 581 648 462 3 10550) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_546 : PLift (RegionOK 581 648 546 3 9983) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_770 : PLift (RegionOK 581 648 770 3 4263) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_858 : PLift (RegionOK 581 648 858 3 7820) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_910 : PLift (RegionOK 581 648 910 3 4061) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_1430 : PLift (RegionOK 581 648 1430 3 4774) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_2002 : PLift (RegionOK 581 648 2002 3 3871) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_2310 : PLift (RegionOK 581 648 2310 3 19216) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_2730 : PLift (RegionOK 581 648 2730 3 18649) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_4290 : PLift (RegionOK 581 648 4290 3 16486) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_6006 : PLift (RegionOK 581 648 6006 2 14017) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_10010 : PLift (RegionOK 581 648 10010 2 7243) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard18_30030 : PLift (RegionOK 581 648 30030 2 22683) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_2 : PLift (RegionOK 649 730 2 5 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_6 : PLift (RegionOK 649 730 6 5 5385) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_10 : PLift (RegionOK 649 730 10 5 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_14 : PLift (RegionOK 649 730 14 5 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_22 : PLift (RegionOK 649 730 22 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_26 : PLift (RegionOK 649 730 26 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_30 : PLift (RegionOK 649 730 30 4 7839) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_42 : PLift (RegionOK 649 730 42 4 6641) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_66 : PLift (RegionOK 649 730 66 4 5385) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_70 : PLift (RegionOK 649 730 70 4 3726) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_78 : PLift (RegionOK 649 730 78 4 5385) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_110 : PLift (RegionOK 649 730 110 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_130 : PLift (RegionOK 649 730 130 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_154 : PLift (RegionOK 649 730 154 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_182 : PLift (RegionOK 649 730 182 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_210 : PLift (RegionOK 649 730 210 4 12915) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_286 : PLift (RegionOK 649 730 286 4 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_330 : PLift (RegionOK 649 730 330 4 11157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_390 : PLift (RegionOK 649 730 390 3 10666) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_462 : PLift (RegionOK 649 730 462 3 9115) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_546 : PLift (RegionOK 649 730 546 3 8624) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_770 : PLift (RegionOK 649 730 770 3 4061) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_858 : PLift (RegionOK 649 730 858 3 6866) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_910 : PLift (RegionOK 649 730 910 3 3726) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_1430 : PLift (RegionOK 649 730 1430 3 4162) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_2002 : PLift (RegionOK 649 730 2002 3 3520) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_2310 : PLift (RegionOK 649 730 2310 3 16233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_2730 : PLift (RegionOK 649 730 2730 3 15742) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_4290 : PLift (RegionOK 649 730 4290 3 13984) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_6006 : PLift (RegionOK 649 730 6006 3 11942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_10010 : PLift (RegionOK 649 730 10010 2 6186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard19_30030 : PLift (RegionOK 649 730 30030 2 19386) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_2 : PLift (RegionOK 731 814 2 5 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_6 : PLift (RegionOK 731 814 6 5 5005) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_10 : PLift (RegionOK 731 814 10 5 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_14 : PLift (RegionOK 731 814 14 5 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_22 : PLift (RegionOK 731 814 22 5 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_26 : PLift (RegionOK 731 814 26 5 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_30 : PLift (RegionOK 731 814 30 4 7839) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_42 : PLift (RegionOK 731 814 42 4 5797) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_66 : PLift (RegionOK 731 814 66 4 5005) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_70 : PLift (RegionOK 731 814 70 4 3241) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_78 : PLift (RegionOK 731 814 78 4 5005) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_110 : PLift (RegionOK 731 814 110 4 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_130 : PLift (RegionOK 731 814 130 4 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_154 : PLift (RegionOK 731 814 154 4 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_182 : PLift (RegionOK 731 814 182 4 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_210 : PLift (RegionOK 731 814 210 4 12915) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_286 : PLift (RegionOK 731 814 286 4 3239) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_330 : PLift (RegionOK 731 814 330 4 11157) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_390 : PLift (RegionOK 731 814 390 4 10666) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_462 : PLift (RegionOK 731 814 462 4 9115) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_546 : PLift (RegionOK 731 814 546 3 8624) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_770 : PLift (RegionOK 731 814 770 3 3726) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_858 : PLift (RegionOK 731 814 858 3 6866) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_910 : PLift (RegionOK 731 814 910 3 3241) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_1430 : PLift (RegionOK 731 814 1430 3 4173) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_2002 : PLift (RegionOK 731 814 2002 3 3431) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_2310 : PLift (RegionOK 731 814 2310 3 16233) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_2730 : PLift (RegionOK 731 814 2730 3 15742) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_4290 : PLift (RegionOK 731 814 4290 3 13984) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_6006 : PLift (RegionOK 731 814 6006 3 11942) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_10010 : PLift (RegionOK 731 814 10010 2 6186) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard20_30030 : PLift (RegionOK 731 814 30030 2 19386) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_2 : PLift (RegionOK 815 920 2 5 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_6 : PLift (RegionOK 815 920 6 5 4413) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_10 : PLift (RegionOK 815 920 10 5 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_14 : PLift (RegionOK 815 920 14 5 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_22 : PLift (RegionOK 815 920 22 5 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_26 : PLift (RegionOK 815 920 26 5 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_30 : PLift (RegionOK 815 920 30 5 7640) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_42 : PLift (RegionOK 815 920 42 4 5695) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_66 : PLift (RegionOK 815 920 66 4 4413) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_70 : PLift (RegionOK 815 920 70 4 3031) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_78 : PLift (RegionOK 815 920 78 4 4413) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_110 : PLift (RegionOK 815 920 110 4 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_130 : PLift (RegionOK 815 920 130 4 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_154 : PLift (RegionOK 815 920 154 4 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_182 : PLift (RegionOK 815 920 182 4 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_210 : PLift (RegionOK 815 920 210 4 12454) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_286 : PLift (RegionOK 815 920 286 4 2989) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_330 : PLift (RegionOK 815 920 330 4 10760) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_390 : PLift (RegionOK 815 920 390 4 10317) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_462 : PLift (RegionOK 815 920 462 4 8815) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_546 : PLift (RegionOK 815 920 546 4 8372) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_770 : PLift (RegionOK 815 920 770 3 3563) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_858 : PLift (RegionOK 815 920 858 3 6678) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_910 : PLift (RegionOK 815 920 910 3 3031) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_1430 : PLift (RegionOK 815 920 1430 3 4173) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_2002 : PLift (RegionOK 815 920 2002 3 3431) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_2310 : PLift (RegionOK 815 920 2310 3 15574) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_2730 : PLift (RegionOK 815 920 2730 3 15131) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_4290 : PLift (RegionOK 815 920 4290 3 13437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_6006 : PLift (RegionOK 815 920 6006 3 11492) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_10010 : PLift (RegionOK 815 920 10010 3 6119) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard21_30030 : PLift (RegionOK 815 920 30030 2 18251) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_2 : PLift (RegionOK 921 1006 2 6 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_6 : PLift (RegionOK 921 1006 6 5 4059) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_10 : PLift (RegionOK 921 1006 10 5 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_14 : PLift (RegionOK 921 1006 14 5 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_22 : PLift (RegionOK 921 1006 22 5 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_26 : PLift (RegionOK 921 1006 26 5 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_30 : PLift (RegionOK 921 1006 30 5 7640) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_42 : PLift (RegionOK 921 1006 42 5 5695) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_66 : PLift (RegionOK 921 1006 66 4 4059) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_70 : PLift (RegionOK 921 1006 70 4 2850) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_78 : PLift (RegionOK 921 1006 78 4 4059) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_110 : PLift (RegionOK 921 1006 110 4 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_130 : PLift (RegionOK 921 1006 130 4 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_154 : PLift (RegionOK 921 1006 154 4 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_182 : PLift (RegionOK 921 1006 182 4 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_210 : PLift (RegionOK 921 1006 210 4 12454) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_286 : PLift (RegionOK 921 1006 286 4 2764) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_330 : PLift (RegionOK 921 1006 330 4 10760) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_390 : PLift (RegionOK 921 1006 390 4 10317) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_462 : PLift (RegionOK 921 1006 462 4 8815) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_546 : PLift (RegionOK 921 1006 546 4 8372) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_770 : PLift (RegionOK 921 1006 770 4 3442) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_858 : PLift (RegionOK 921 1006 858 3 6678) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_910 : PLift (RegionOK 921 1006 910 3 2999) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_1430 : PLift (RegionOK 921 1006 1430 3 4173) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_2002 : PLift (RegionOK 921 1006 2002 3 3431) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_2310 : PLift (RegionOK 921 1006 2310 3 15574) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_2730 : PLift (RegionOK 921 1006 2730 3 15131) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_4290 : PLift (RegionOK 921 1006 4290 3 13437) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_6006 : PLift (RegionOK 921 1006 6006 3 11492) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_10010 : PLift (RegionOK 921 1006 10010 3 6119) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def patternGuard22_30030 : PLift (RegionOK 921 1006 30030 2 18251) := ⟨by decide +kernel⟩

end OMA.GoldbachMainTerm



namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand00 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 58 ≤ mainCut n) (hU : mainCut n ≤ 64) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard00_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand01 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 65 ≤ mainCut n) (hU : mainCut n ≤ 76) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard01_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand02 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 77 ≤ mainCut n) (hU : mainCut n ≤ 90) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard02_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand03 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 91 ≤ mainCut n) (hU : mainCut n ≤ 102) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard03_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand04 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 103 ≤ mainCut n) (hU : mainCut n ≤ 114) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard04_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand05 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 115 ≤ mainCut n) (hU : mainCut n ≤ 140) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard05_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand06 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 141 ≤ mainCut n) (hU : mainCut n ≤ 158) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard06_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand07 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 159 ≤ mainCut n) (hU : mainCut n ≤ 182) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard07_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand08 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 183 ≤ mainCut n) (hU : mainCut n ≤ 212) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard08_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand09 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 213 ≤ mainCut n) (hU : mainCut n ≤ 236) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard09_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand10 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 237 ≤ mainCut n) (hU : mainCut n ≤ 266) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard10_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand11 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 267 ≤ mainCut n) (hU : mainCut n ≤ 302) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard11_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand12 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 303 ≤ mainCut n) (hU : mainCut n ≤ 328) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard12_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand13 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 329 ≤ mainCut n) (hU : mainCut n ≤ 364) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard13_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand14 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 365 ≤ mainCut n) (hU : mainCut n ≤ 410) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard14_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand15 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 411 ≤ mainCut n) (hU : mainCut n ≤ 468) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard15_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand16 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 469 ≤ mainCut n) (hU : mainCut n ≤ 536) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard16_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand17 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 537 ≤ mainCut n) (hU : mainCut n ≤ 580) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard17_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand18 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 581 ≤ mainCut n) (hU : mainCut n ≤ 648) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard18_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand19 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 649 ≤ mainCut n) (hU : mainCut n ≤ 730) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard19_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand20 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 731 ≤ mainCut n) (hU : mainCut n ≤ 814) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard20_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand21 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 815 ≤ mainCut n) (hU : mainCut n ≤ 920) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard21_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm
open Finset


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem patternBand22 {n b : ℕ} (hn : 0 < n) (hN : n ≤ 100000000)
    (hL : 921 ≤ mainCut n) (hU : mainCut n ≤ 1006) (hb : b = n.gcd 30030)
    (hm : b ∈ smallMasks) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  simp only [smallMasks,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_2.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_6.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_10.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_14.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_22.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_26.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_30.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_42.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_66.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_70.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_78.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_110.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_130.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_154.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_182.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_210.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_286.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_330.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_390.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_462.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_546.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_770.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_858.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_910.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_1430.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_2002.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_2310.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_2730.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_4290.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_6006.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_10010.down
  · exact region_certifies hn hN hL hU (by decide) hb patternGuard22_30030.down

end OMA.GoldbachMainTerm


namespace OMA.GoldbachMainTerm

theorem main_term_through_hundred_million {n : ℕ} (hn : 50000 < n) (hN : n ≤ 100000000)
    (he : Even n) : mainStatement n := by
  obtain ⟨hstart,hstop⟩ := cutoff_hundred_million hn hN
  have hm := gcd_mem_smallMasks he
  by_cases h267 : mainCut n < 267
  · by_cases h115 : mainCut n < 115
    · by_cases h77 : mainCut n < 77
      · by_cases h65 : mainCut n < 65
        · exact patternBand00 (by omega) hN (by omega) (by omega) rfl hm
        · exact patternBand01 (by omega) hN (by omega) (by omega) rfl hm
      · by_cases h91 : mainCut n < 91
        · exact patternBand02 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h103 : mainCut n < 103
          · exact patternBand03 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand04 (by omega) hN (by omega) (by omega) rfl hm
    · by_cases h183 : mainCut n < 183
      · by_cases h141 : mainCut n < 141
        · exact patternBand05 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h159 : mainCut n < 159
          · exact patternBand06 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand07 (by omega) hN (by omega) (by omega) rfl hm
      · by_cases h213 : mainCut n < 213
        · exact patternBand08 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h237 : mainCut n < 237
          · exact patternBand09 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand10 (by omega) hN (by omega) (by omega) rfl hm
  · by_cases h537 : mainCut n < 537
    · by_cases h365 : mainCut n < 365
      · by_cases h303 : mainCut n < 303
        · exact patternBand11 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h329 : mainCut n < 329
          · exact patternBand12 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand13 (by omega) hN (by omega) (by omega) rfl hm
      · by_cases h411 : mainCut n < 411
        · exact patternBand14 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h469 : mainCut n < 469
          · exact patternBand15 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand16 (by omega) hN (by omega) (by omega) rfl hm
    · by_cases h731 : mainCut n < 731
      · by_cases h581 : mainCut n < 581
        · exact patternBand17 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h649 : mainCut n < 649
          · exact patternBand18 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand19 (by omega) hN (by omega) (by omega) rfl hm
      · by_cases h815 : mainCut n < 815
        · exact patternBand20 (by omega) hN (by omega) (by omega) rfl hm
        · by_cases h921 : mainCut n < 921
          · exact patternBand21 (by omega) hN (by omega) (by omega) rfl hm
          · exact patternBand22 (by omega) hN (by omega) (by omega) rfl hm

end OMA.GoldbachMainTerm




theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H3 := by
  intro n hn hN he
  exact OMA.GoldbachMainTerm.main_term_through_hundred_million hn hN he
