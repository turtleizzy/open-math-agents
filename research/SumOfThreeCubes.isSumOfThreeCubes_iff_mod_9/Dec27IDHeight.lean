import Dec27IDScale

/-! Explicit degree bounds for the common denominator and all three numerators. -/
namespace ThreeCubesResearch.ID.Sextic.Scale

variable {T K e w k b : ℤ}

structure Small (T K e w k : ℤ) : Prop where
  t : 1 ≤ T
  size : T^3 ≤ K
  width : 1 ≤ w
  pos : 1 ≤ e
  parity : e ≤ 2
  bound : e*w+1 ≤ T
  slope : |k| ≤ K
  target : |M e w k| ≤ K

namespace Small
variable (h : Small T K e w k)
include h

theorem one : 1 ≤ K := by
  have ht := h.t
  exact le_trans (one_le_pow₀ ht) h.size

theorem depth : T ≤ K := by
  have ht := h.t
  exact le_trans (by simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ (3:ℕ) by decide)) h.size

theorem width_le : w ≤ T := by
  have hw := h.width
  have h1 := h.pos
  have hb := h.bound
  nlinarith

theorem H_le : |H w k| ≤ 3*K^2 := by
  have hw : |w| ≤ K := by
    rw [abs_of_pos (show 0 < w from h.width)]
    exact h.width_le.trans h.depth
  have hk := h.slope
  have hK : 0 < K := h.one
  unfold H
  calc
    _ ≤ |k^2 + k*w| + |w^2| := abs_add_le _ _
    _ ≤ |k^2| + |k*w| + |w^2| := by gcongr; exact abs_add_le _ _
    _ ≤ K^2 + K*K + K^2 := by rw [abs_mul,abs_pow,abs_pow]; gcongr
    _ = _ := by ring

theorem R_le : |R e w k| ≤ 6*K^3 := by
  have ht : 0 < T := h.t
  have hk : 0 < K := h.one
  have hw : 0 < w := h.width
  have he : 0 < e := h.pos
  have h1 := h.slope
  have h2 := h.H_le
  have h3 := h.bound
  have h4 := h.width_le
  have h5 : e*w ≤ T := by omega
  have add : |(e*w+1)^2 * w^3 + 2*k*w^2| ≤ T^2*T^3 + 2*K*T^2 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_of_pos (by positivity : 0 < (e*w+1)^2 * w^3),abs_mul,abs_mul,
      abs_of_pos (by decide : (0:ℤ)<2),abs_of_pos (by positivity : 0 < w^2)]
    gcongr
  unfold R
  calc
    _ ≤ |k*H w k| + |e*w*((e*w+1)^2*w^3+2*k*w^2)| := abs_sub _ _
    _ ≤ K*(3*K^2) + T*(T^2*T^3+2*K*T^2) := by
      rw [abs_mul,abs_mul (e*w),abs_of_pos (by positivity : 0 < e*w)]
      gcongr
    _ = 3*K^3 + (T^3)^2 + 2*K*T^3 := by ring
    _ ≤ 3*K^3 + K^2 + 2*K*K := by have := h.size; gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr h.one)]

theorem E_le : |E e w k| ≤ 27*K^4 := by
  have hk : 0 < K := h.one
  have hw : 0 < w := h.width
  have he : 0 < e := h.pos
  have h1 := h.slope
  have h2 := h.H_le
  have h3 := h.bound.trans h.depth
  have h4 := h.width_le.trans h.depth
  have h5 : e*w ≤ K := by omega
  have h6 := h.R_le
  have h7 := h.parity
  have add : |e*k+e*w+1| ≤ 3*K := by
    rw [add_assoc]
    calc
      _ ≤ |e*k| + |e*w+1| := abs_add_le _ _
      _ ≤ 2*K + K := by rw [abs_mul,abs_of_pos he,abs_of_pos (by positivity : 0<e*w+1)]; gcongr
      _ = _ := by ring
  unfold E
  calc
    _ ≤ |(e*k+e*w+1)*R e w k| + |3*(e*w)*w*H w k| := abs_add_le _ _
    _ ≤ 3*K*(6*K^3) + 3*K*K*(3*K^2) := by
      rw [abs_mul,abs_mul (3*(e*w)*w),abs_of_pos (by positivity : 0<3*(e*w)*w)]
      gcongr
    _ = _ := by ring

private theorem large_le {p u : ℤ}
    (heq : e*(p^2+3*u^2) = 4*((E e w k)^3-(M e w k)^2*(R e w k)^3)) :
    |p| ≤ 300*K^6 := by
  have hk : 0 < K := h.one
  have h1 := h.E_le
  have h2 := h.target
  have h3 := h.R_le
  have he := h.pos
  have hs : |p|^2 ≤ (300*K^6)^2 := by
    rw [sq_abs]
    calc
      _ ≤ e*(p^2+3*u^2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ p^2+3*u^2 by positivity)]
      _ ≤ 4*|(E e w k)^3-(M e w k)^2*(R e w k)^3| := by
        rw [heq]; gcongr; exact le_abs_self _
      _ ≤ 4*(|(E e w k)^3|+|(M e w k)^2*(R e w k)^3|) := by gcongr; exact abs_sub _ _
      _ ≤ 4*((27*K^4)^3+K^2*(6*K^3)^3) := by rw [abs_mul,abs_pow,abs_pow,abs_pow]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ K^11 by positivity) (sub_nonneg.mpr h.one),
          show 0 ≤ K^12 by positivity]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hs

theorem P_le : |P e w k| ≤ 300*K^6 := by
  apply h.large_le (u:=P e w k - 6*(e*w)*M e w k*w^5)
  linear_combination -4 * scaledSquare e w k

theorem B_le : |B e w k| ≤ 300*K^6 := by
  apply h.large_le (u:=B e w k - 6*(e*w)*M e w k*w^5)
  unfold B
  linear_combination -4 * scaledSquare e w k

theorem C_le : |C e w k| ≤ 300*K^6 := by
  have hk : 0 < K := h.one
  have hw : 0 < w := h.width
  have h1 := h.target
  have h2 := h.width_le.trans h.depth
  have h3 := h.R_le
  unfold C
  calc
    _ ≤ 3*K*K^2*(6*K^3) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3),abs_of_pos (by positivity : 0<w^2)]
      gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ K^6 by positivity]

theorem F_le (hb : |b| ≤ T) : |b * F e w k| ≤ 81*T^3*K^4 := by
  have ht : 0 < T := h.t
  have hk : 0 < K := h.one
  have hw : 0 < w := h.width
  have h1 := h.width_le
  have h2 := h.E_le
  unfold F
  calc
    _ ≤ T*(3*T^2*(27*K^4)) := by
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 3*w^2)]
      gcongr
    _ = _ := by ring

end Small

#print axioms Small.P_le
#print axioms Small.B_le
#print axioms Small.C_le
#print axioms Small.F_le

end ThreeCubesResearch.ID.Sextic.Scale
