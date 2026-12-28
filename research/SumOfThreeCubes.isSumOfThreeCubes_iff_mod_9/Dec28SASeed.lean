import Dec28SARow
import Dec28SAPade
import Dec28SAPlain

/-!
Pass from an normalized split seed and integral inner parameter m to the coordinates
`x = n/k^3`, `t = m/(scaleTwo n)^5` and `T = k^10 t`.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {K : Type*} [Field K] [CharZero K]

section
variable [LinearOrder K] [IsStrictOrderedRing K]

theorem small_ratio {n k : K} (big : 80*(|n|+2) < k) : |n/k^3| < 1/1000 := by
  have hk : 160 < k := by linarith [abs_nonneg n]
  have hp : 0 < k := by linarith
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (160:K)) hk.le 2
  have hm := mul_le_mul_of_nonneg_right hs hp.le
  rw [abs_div,abs_pow,abs_of_pos hp,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem good_of_small {x : K} (small : |x| < 1/1000) : Good x := by
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  have hs := mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)
  have hu := sq_nonneg x
  constructor
  · unfold a
    exact ne_of_gt (by linarith)
  · unfold b
    exact ne_of_gt (by linarith)
  · unfold u
    exact ne_of_gt (by linarith)
  · unfold v
    exact ne_of_gt (by linarith)
  · unfold h
    exact ne_of_gt (by linarith)
  unfold F
  exact mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))

theorem Good.P₁_neg {x : K} (hx : Good x) (small : |x| < 1/1000) : P₁ x < 0 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  have hs := mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)
  have hu := sq_nonneg x
  have ha : 0 < a x := by unfold a; linarith
  have hb : 0 < b x := by unfold b; linarith
  have hh : 0 < h x := by unfold h; linarith
  have hal : 0 < alpha x := by unfold alpha u v; exact mul_pos (by linarith) (by linarith)
  rw [hx.P₁_eq]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) hb) ha) hh) hal

end

variable {n C D k r Y d m : ℤ} {U : Vec ℤ} {T V : Eis}

theorem of_seed (seed : Normalized n k C D U)
    (w : Row n C D r Y d T V U) (eq : d = ell (T*V)) :
    Coordinates n (rawC n k) (rawD n k) (scaleTwo n*r) (-k^2) (2*k) 2
      (ell T) (diff T) d := by
  have hc := (of_row w eq).scale (scaleTwo n)
  rw [seed.chart.c,seed.chart.d,seed.re,seed.lin,seed.quad] at hc
  exact hc

theorem seed_pos (seed : Normalized n k C D U) : 0 < k := by
  linarith [seed.chart.big,abs_nonneg n]

theorem seed_good [LinearOrder K] [IsStrictOrderedRing K] (seed : Normalized n k C D U) :
    Good ((n:K)/k^3) := by
  apply good_of_small
  apply small_ratio
  exact_mod_cast seed.chart.big

theorem seed_A (seed : Normalized n k C D U) :
    A n (rawC n k) (rawD n k) = scaleTwo n ^ 6*A n C D := by
  unfold rawC rawD A
  rw [← seed.chart.c,← seed.chart.d,A_scale]

theorem scale_ne (n : ℤ) : (scaleTwo n:K) ≠ 0 := by
  unfold scaleTwo
  split <;> norm_num

def inner (K : Type*) [Field K] (n m : ℤ) : K := (m:K)/(scaleTwo n:K)^5

theorem inner_integral (n m : ℤ) : ∃ i : ℤ, 32*inner K n m = (i:K) := by
  by_cases he : n%2 = 0
  · exact ⟨32*m, by simp [inner,scaleTwo,he]⟩
  refine ⟨m,?_⟩
  simp only [inner,scaleTwo,if_neg he,Int.cast_ofNat]
  ring

theorem raw_A (seed : Normalized n k C D U) :
    (scaleTwo n:K)^6*(A n C D:K) = (k:K)^12*alpha ((n:K)/k^3) := by
  have hk : (k:K) ≠ 0 := by exact_mod_cast (seed_pos seed).ne'
  have h := congrArg (fun i : ℤ => (i:K)) (seed_A seed).symm
  simp only [A,rawC,rawD] at h
  push_cast at h
  unfold A
  push_cast
  rw [h,alpha_eq]
  unfold a delta b
  field_simp [hk]

theorem raw_parameter (seed : Normalized n k C D U) (m : ℤ) :
    (scaleTwo n:K)*((A n C D:K)*m) =
      (k:K)^2*(alpha ((n:K)/k^3)*((k:K)^10*inner K n m)) := by
  unfold inner
  have h := raw_A (K:=K) seed
  rw [show (k:K)^2*(alpha ((n:K)/k^3)*((k:K)^10*((m:K)/(scaleTwo n:K)^5))) =
    (k:K)^12*alpha ((n:K)/k^3)*((m:K)/(scaleTwo n:K)^5) by ring,← h]
  field_simp [scale_ne (K:=K) n]

theorem seed_equations (seed : Normalized n k C D U)
    (w : Row n C D (A n C D*m) Y d T V U) (eq : d = ell (T*V)) :
    Equations (k:K) ((n:K)/k^3) ((k:K)^10*inner K n m) (ell T) (diff T) d := by
  have hc := (of_seed seed w eq).cast (K:=K)
  unfold rawC rawD at hc
  push_cast at hc
  have hk : (k:K) ≠ 0 := by exact_mod_cast (seed_pos seed).ne'
  exact normalize hc hk (by field_simp [hk]) (raw_parameter seed m)

#print axioms small_ratio
#print axioms good_of_small
#print axioms Good.P₁_neg
#print axioms of_seed
#print axioms seed_good
#print axioms seed_A
#print axioms inner_integral
#print axioms raw_A
#print axioms raw_parameter
#print axioms seed_equations

end ThreeCubesResearch.CubicBalance.SkewAlgebra
