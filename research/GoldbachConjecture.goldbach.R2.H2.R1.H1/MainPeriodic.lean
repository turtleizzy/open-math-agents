import MainFiniteWeights
import MainLanes

/-! The packed coprimality mask on a block of even inputs is a slice of a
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

#print axioms main_block
#print axioms sliceMask_eq
end OMA.GoldbachMainTerm
