import Dec27Pencil

/-! An archimedean estimate and a congruence force a square to have the expected root. -/
namespace ThreeCubesResearch.QuarticPencil

variable {n s a b w : ℤ}

theorem deviation (hs : 0 < s) (hm : 12*|n| ≤ s*a) (hb : 3*|b| ≤ 2*a)
    (hw : w^2=(s*a-3*n)^2-4*n*s*b) :
    (|w|-s*a)^2 ≤ 25*n^2 := by
  have ha : 0 ≤ a := by linarith [abs_nonneg b]
  have ht : |6*a+4*b| ≤ 26*a / 3 := by
    have h1 := le_abs_self b
    have h2 := neg_le_abs b
    rw [abs_le]
    constructor <;> omega
  have he : 3*|n*s*(6*a+4*b)| ≤ 26*|n| *(s*a) := by
    rw [abs_mul,abs_mul,abs_of_pos hs]
    have hh : 3*|6*a+4*b| ≤ 26*a := by omega
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (abs_nonneg n) hs.le)]
  have hlo := neg_le_abs (n*s*(6*a+4*b))
  have hhi := le_abs_self (n*s*(6*a+4*b))
  have hma := mul_le_mul_of_nonneg_right hm (abs_nonneg n)
  have h1 : (s*a-5*|n|)^2 ≤ |w|^2 := by
    linarith only [sq_abs w,hw,sq_abs n,he,hhi,hma]
  have h2 : |w|^2 ≤ (s*a+5*|n|)^2 := by
    linarith only [sq_abs w,hw,sq_abs n,he,hlo,hma,sq_nonneg n]
  have h3 := (sq_le_sq₀ (show 0 ≤ s*a-5*|n| by linarith [abs_nonneg n])
    (abs_nonneg w)).mp h1
  have h4 := (sq_le_sq₀ (abs_nonneg w)
    (show 0 ≤ s*a+5*|n| by linarith [abs_nonneg n])).mp h2
  calc
    _ ≤ (5*|n|)^2 := (sq_le_sq).mpr (by
      rw [abs_of_nonneg (show (0:ℤ)≤5*|n| by positivity),abs_le]
      constructor <;> linarith)
    _ = 25*n^2 := by rw [mul_pow,sq_abs]; norm_num

theorem force (hn : n≠0) (hs : 8*n^2 < s) (hm : 12*|n| ≤ s*a)
    (hb : 3*|b| ≤ 2*a) (hw : w^2=(s*a-3*n)^2-4*n*s*b) : b=0 := by
  have hs' : 0 < s := by linarith [sq_nonneg n]
  have hd : 2*s ∣ (|w|-s*a)^2-9*n^2 := by
    refine ⟨a*(s*a-|w|-3*n)-2*n*b,?_⟩
    linear_combination sq_abs w + hw
  have hc := deviation hs' hm hb hw
  have he : (|w|-s*a)^2-9*n^2=0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      have h₁ := sq_nonneg (|w|-s*a)
      have h₂ := sq_nonneg n
      omega)
  have hf : (|w|-s*a+3*n)*(|w|-s*a-3*n)=0 := by linear_combination he
  have hp := mul_ne_zero hn hs'.ne'
  rcases mul_eq_zero.mp hf with h|h
  · apply (mul_eq_zero.mp (show n*s*b=0 by
      linarith only [sq_abs w,hw,congrArg (fun t : ℤ => t^2) (show |w|=s*a-3*n by linarith only [h])])).resolve_left hp
  · have hz : n*s*(b+3*a)=0 := by
      linarith only [sq_abs w,hw,congrArg (fun t : ℤ => t^2) (show |w|=s*a+3*n by linarith only [h])]
    have hv := (mul_eq_zero.mp hz).resolve_left hp
    linarith [le_abs_self b,neg_le_abs b,abs_nonneg b]

#print axioms force

end ThreeCubesResearch.QuarticPencil
