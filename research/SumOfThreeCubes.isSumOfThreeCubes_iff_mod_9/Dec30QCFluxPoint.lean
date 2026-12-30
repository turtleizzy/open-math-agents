import Dec30QCFluxEnvelope

/-! Rational data describing an integral point adjacent to a flex. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

structure Point (l m n c k p q t N : ℚ) : Prop where
  ci : c∈ZQ
  cn : c≠0
  cb : |c| ≤ N
  nb : |n| ≤ N
  ki : k∈ZQ
  pi : p∈ZQ
  ti : t∈ZQ
  tn : t≠0
  qt : q=k*t
  small : |p/q| ≤ rad N
  eq : q^3*cubic l m (c/k) (p/q) 1=4*n*c^3

variable (s : Point l m n c k p q t N) (g : Huge N |k|)
include s g

omit s in
theorem Huge.ne : k≠0 := abs_pos.mp g.pos

theorem Point.qne : q≠0 := by rw [s.qt]; exact mul_ne_zero g.ne s.tn

omit g in
theorem Point.q_mem : q∈ZQ := by rw [s.qt]; exact ZQ.mul_mem s.ki s.ti

omit g in
theorem Point.q_abs : |k| ≤ |q| := by
  rw [s.qt,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (int_abs s.ti s.tn)

omit s in
theorem Huge.z_abs : |k| * |c/k|=|c| := by
  rw [abs_div,mul_div_cancel₀ _ g.pos.ne']

theorem Point.z_high : |k| * |c/k| ≤ N := by rw [g.z_abs]; exact s.cb

theorem Point.z_low : 1 ≤ |k| * |c/k| := by rw [g.z_abs]; exact int_abs s.ci s.cn

theorem Point.err : |cubic l m (c/k) (p/q) 1| ≤ N^5/|q| ^3 := by
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr (s.qne g)) _)).mpr
  rw [mul_comm,← abs_pow,← abs_mul,s.eq,abs_mul,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0:ℚ)<4)]
  have := g.base
  exact (mul_le_mul (mul_le_mul (show 4≤N by linarith [g.big]) s.nb
    (abs_nonneg _) (by linarith)) (pow_le_pow_left₀ (abs_nonneg _) s.cb 3)
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem Point.approx (f : Region l m a N) (hb : Branch l m a u v w)
    (hm : Touch a u L P Q) (hp : mass 1 P ≤ N^h) (hq : mass 1 Q ≤ N^h) :
    |P.eval (c/k)-p/q*Q.eval (c/k)| ≤
      N^h*(6*(N^3/|k|)^L+N^5/|q| ^3) := by
  have hk := g.pos
  have hn := f.pos
  have ha := int_abs (scale_int f.scale) f.scale.nonzero
  have hx : |(c/k)/a| ≤ rad N*(N^3/|k|) := by
    rw [abs_div]
    apply le_trans (div_le_self (abs_nonneg _) ha)
    rw [show rad N*(N^3/|k|)=N/|k| by unfold rad; field_simp]
    rw [abs_div]
    exact div_le_div_of_nonneg_right s.cb hk.le
  have ht : N^3/|k| ≤ 1 :=
    (div_le_one hk).mpr (g.low (by decide : 3 ≤ 100000000)).le
  have hv := hb.pade f hm (by positivity) ht hx s.small hp hq
  rw [mul_div_cancel₀ _ f.scale.nonzero] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (s.err g)) (by positivity))

#print axioms Point.q_abs
#print axioms Point.err
#print axioms Point.approx


end
end Flux

end ThreeCubesResearch.QC
