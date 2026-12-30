import Dec30IXCross

/-! Bounds for the two mixed pair sums and the square displacement. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 1000000

variable {v m k : ℤ}

theorem k_bounds (hv : 0 < v) (hm : 5*v ≤ m) (hk : 0 < k)
    (e : W v m k = 0) :
    k^2 ≤ 20*v*m^2 ∧ k ≤ 5*v*m ∧ k ≤ m^2 := by
  have hp : 0 < m := by omega
  have ha : 25*k^2 ≤ (9*k-4)^2 := by nlinarith
  have hb : k^2 ≤ 20*v*m^2 := by
    unfold W delta at e
    nlinarith only [ha,e,hv,sq_nonneg v,sq_nonneg m,
      show 0 < v*m^2 by positivity]
  have hc : k ≤ 5*v*m := by
    have H : 20*v ≤ 25*v^2 := by nlinarith
    have : k^2 ≤ (5*v*m)^2 := by
      nlinarith only [hb,mul_le_mul_of_nonneg_right H (sq_nonneg m)]
    nlinarith only [this,hk,show 0 < 5*v*m by positivity]
  exact ⟨hb, hc, hc.trans (by nlinarith)⟩

theorem coordinate_bounds (hv : 0 < v) (hm : 5*v ≤ m) (hk : 0 < k)
    (e : W v m k = 0) :
    15000*m^3 ≤ z v m k+x v m k-1 ∧
    15000*m^3 ≤ x v m k-z v m k-1 ∧
    4*j v k < z v m k+x v m k-1 := by
  have hp : 0 < m := by omega
  have hk2 := (k_bounds hv hm hk e).2.2
  have hm2 : m ≤ m^2 := by nlinarith
  have hm3 : m^2 ≤ m^3 := by nlinarith [mul_le_mul_of_nonneg_right hm2 hp.le]
  have hx : 16606*m^3 ≤ x v m k := by
    unfold x
    nlinarith only [hv, hk2, hm3, sq_nonneg v,
      show 0 < m*(v+1) by positivity, mul_le_mul_of_nonneg_right hk2 hp.le]
  have hz : -1114*m^2 ≤ z v m k ∧ z v m k ≤ 114*m^2 := by
    unfold z
    constructor <;> omega
  have hj : j v k ≤ 1444*m^2 := by
    unfold j
    have := sq_nonneg v
    omega
  constructor
  · nlinarith only [hp,hm2,hm3,hx,hz.1]
  constructor
  · nlinarith only [hp,hm2,hm3,hx,hz.2]
  · nlinarith only [hp,hm2,hm3,hx,hz.1,hj]

theorem error_bound (hv : 0 < v) (hm : 5*v ≤ m) (hk : 0 < k)
    (e : W v m k = 0) (hj : 0 < j v k) :
    j v k ^ 3 ≤ 22000000*v^2*(z v m k+x v m k-1) := by
  have hp : 0 < m := by omega
  have h0 : j v k ≤ 1444*k := by
    unfold j
    have := sq_nonneg v
    omega
  obtain ⟨h1,h2,_⟩ := k_bounds hv hm hk e
  have h3 := (coordinate_bounds hv hm hk e).1
  calc
    j v k ^ 3 ≤ (1444*k)^3 := pow_le_pow_left₀ hj.le h0 _
    _ = 1444^3 * (k^2 * k) := by ring
    _ ≤ 1444^3 * ((20*v*m^2)*(5*v*m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hk.le (by positivity)) (by norm_num)
    _ ≤ 22000000*v^2*(15000*m^3) := by
      nlinarith only [show 0 < v^2*m^3 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

#print axioms coordinate_bounds
#print axioms error_bound

end ThreeCubesResearch.IX.Cross
