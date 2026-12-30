import Dec30QCFluxEval

/-! Two scalar inequalities suffice to force the discrepancy below the lattice spacing. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem squeeze (hN : 24 ≤ N) (hk : 0 < k) (hq : 0 < q) (hc : 0 < c)
    (hr : r ≤ N^h*(6*(N^3/k)^L+N^5/q^3))
    (h₁ : k^d*q*N^(h+3*L+1) ≤ c*k^L)
    (h₂ : k^d*N^(h+6) ≤ c*q^2) : k^d*q*r < c := by
  have hn : 0 < N := by linarith
  have h₃ : N*(k^d*q*(N^h*(N^3/k)^L)) ≤ c := by
    rw [div_pow,← pow_mul]
    rw [pow_add,pow_add,pow_one] at h₁
    field_simp
    convert h₁ using 1 <;> ring
  have h₄ : N*(k^d*q*(N^h*(N^5/q^3))) ≤ c := by
    rw [pow_add] at h₂
    field_simp
    convert h₂ using 1 <;> ring
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity : 0≤k^d*q))
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [h₃,h₄,mul_lt_mul_of_pos_right (show 7 < N by linarith) hc]

structure Huge (N k : ℚ) : Prop where
  big : 24 ≤ N
  high : N^100000000 < k

theorem Huge.base (s : Huge N k) : 1 < N := by linarith [s.big]

theorem Huge.low (s : Huge N k) {j : ℕ} (hj : j ≤ 100000000) :
    N^j < k := (pow_le_pow_right₀ s.base.le hj).trans_lt s.high

theorem Huge.one (s : Huge N k) : 1 < k := by
  simpa using (s.low (show 0 ≤ 100000000 by decide))

theorem Huge.pos (s : Huge N k) : 0 < k := zero_lt_one.trans s.one

theorem Huge.scale (s : Huge N k) (hi : i ≤ 100000000*j) :
    N^i ≤ k^j := by
  apply le_trans (pow_le_pow_right₀ s.base.le hi)
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans s.base.le) _) s.high.le _

theorem Huge.high_err (s : Huge N k) (hb : 10 ≤ b)
    (hq : k^(60*b) ≤ q) (hq' : q ≤ k^(66*b))
    (hr : r ≤ N^(141000*b)*(6*(N^3/k)^(195*b)+N^5/q^3)) :
    k^(110*b)*q*r < 1 := by
  have hk := s.pos
  have hn : 0 < N := zero_lt_one.trans s.base
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hq
  apply squeeze s.big hk hq₀ zero_lt_one hr
  · have h := s.scale (show 141000*b+3*(195*b)+1 ≤ 100000000*(19*b) by omega)
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hq' (by positivity)) h
      (by positivity) (by positivity))
    rw [one_mul,← pow_add,← pow_add,show 110*b+66*b+19*b=195*b by omega]
  have h := s.scale (show 141000*b+6 ≤ 100000000*(10*b) by omega)
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [one_mul,← pow_add,show 110*b+10*b=60*b*2 by omega,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hq _

#print axioms squeeze
#print axioms Huge.high_err


end
end Flux

end ThreeCubesResearch.QC
