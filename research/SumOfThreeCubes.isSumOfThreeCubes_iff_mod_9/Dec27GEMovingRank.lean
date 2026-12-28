import Dec26WeightedCubeShift

/-! Numerical margins and the Selmer dimension bookkeeping for
a growing cube divisor in a prescribed integer-coordinate slice.
The determinant estimate and the analytic sieve are on paper. -/
namespace ThreeCubesResearch.GEMovingRank
open Real Finset

theorem margins :
    (14/3*log 2-4/3*log 3 < 13/8*log 3) ∧
    (34/9*log 2+5/9*log 5-5/3*log 3 < 13/8*log 3) := by
  constructor
  · have h := Real.log_lt_log (show (0:ℝ)<2^112 by positivity)
      (show (2:ℝ)^112<3^71 by norm_num)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  · have h := Real.log_lt_log (show (0:ℝ)<2^272*5^40 by positivity)
      (show (2:ℝ)^272*5^40<3^237 by
        rw [show (2:ℝ)^272=(2^136)^2 by rw [←pow_mul]]
        norm_num)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
    norm_num at h
    linarith only [h]

noncomputable def penalty (cost : ℕ → ℕ) (Y : ℝ) (p : ℕ) : ℝ :=
  max 0 (cost p/3 - 2001/1000*(log p/log Y))

theorem cutoff {Y : ℝ} (hY : 1<Y) (S : Finset ℕ) (cost : ℕ → ℕ)
    (hp : ∀ p∈S, 0<p) (hc : ∀ p∈S, 4≤cost p)
    (hR : (∏ p ∈ S, (p:ℝ))^11 ≤ Y^35)
    (hw : (∑ p∈S, penalty cost Y p)<13/8) :
    (∑ p∈S, cost p)<24 ∧ S.card≤5 := by
  have lp := Real.log_pos hY
  have pos : ∀ p ∈ S, (0:ℝ)<p := fun p h => Nat.cast_pos.mpr (hp p h)
  have h := Real.log_le_log (pow_pos (Finset.prod_pos pos) 11) hR
  rw [Real.log_pow, Real.log_pow, Real.log_prod (fun p h => (pos p h).ne')] at h
  norm_num at h
  have hs : (∑ p∈S, log p/log Y) ≤ 35/11 := by
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ lp).mpr
    linarith only [h]
  have hwt := Finset.sum_le_sum (s:=S)
    (f:=fun p : ℕ => (cost p:ℝ)/3-2001/1000*(log p/log Y))
    (g:=penalty cost Y) (fun _ _ => le_max_right _ _)
  have hs₀ : (∑ p∈S, (cost p:ℝ)/3)=(∑ p∈S, (cost p:ℝ))/3 := by
    simp only [div_eq_mul_inv, ←Finset.sum_mul]
  rw [sum_sub_distrib,hs₀,←mul_sum] at hwt
  have hmax : (∑ p∈S, (cost p:ℝ))<24 := by linarith only [hs,hwt,hw]
  have H : (∑ p∈S, cost p)<24 := by exact_mod_cast hmax
  have H' : (∑ _p∈S, 4)<∑ p∈S, cost p ∨ (∑ _p∈S, 4)=∑ p∈S, cost p :=
    lt_or_eq_of_le (sum_le_sum hc)
  rw [sum_const,smul_eq_mul] at H'
  exact ⟨H,by omega⟩

theorem seven {w r a b m c : ℕ}
    (budget : c<24) (weights : 6*w≤c+2*r)
    (parity : r%2=0) (space : a≤w)
    (ratio : a=b+r) (bound : m+1≤a+b) : m≤5 := by omega

theorem eight {w r a b m c : ℕ}
    (budget : c<24) (weights : 5*w≤c+r)
    (rare : a=w → 6*w≤c)
    (parity : r%2=1) (space : a≤w)
    (ratio : a+1=b+r) (bound : m+1≤a+b) : m≤5 := by omega

theorem exponents {β : ℝ} (lo : 91/100 ≤ β) (hi : β ≤ 1001/1000) :
    let μ := (7-3*β)/11+1/10000
    1/3<μ ∧ 2*μ<β ∧ 2*μ<1 ∧ 2*(β+μ)/3+1/10000<11/12 := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem transfer {n z d m R a b : ℤ} (h : n=z^3+d^3*R)
    (hm : m∣d) (hp : a^3+b^3=m^3*R) :
    ∃ X Y : ℤ, z^3+X^3+Y^3=n := by
  obtain ⟨k,rfl⟩ := hm
  exact ⟨k*a,k*b,by linear_combination k^3*hp-h⟩

#print axioms margins
#print axioms cutoff
#print axioms seven
#print axioms eight
#print axioms exponents
#print axioms transfer
end ThreeCubesResearch.GEMovingRank
