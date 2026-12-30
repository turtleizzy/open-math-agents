import Dec30QCFluxCap

/-! A bounded common denominator for the moving coefficients. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

structure Envelope (l m a r N : ℚ) : Prop extends Limit l m a N where
  left : |l| ≤ N
  right : |m| ≤ N
  clear : r ∈ ZQ
  rne : r ≠ 0
  bound : |r| ≤ N
  rl : r*l ∈ ZQ
  rm : r*m ∈ ZQ

theorem Whole.sub (hp : Whole P) (hq : Whole Q) : Whole (P-Q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem Whole.num (j : ℕ) : Whole (j:Poly) := by
  simpa using Whole.C (show (j:ℚ)∈ZQ by simp)

theorem Envelope.cubic (s : Envelope l m a r N) (hp : Whole P) (hq : Whole Q) :
    Whole (C (r^3)*E l m P Q) := by
  have hr := Whole.C s.clear
  have hu := Whole.C s.rl
  have hv := Whole.C s.rm
  have h₁ := ((hr.mul Whole.X).mul hq).sub (hu.mul hp)
  have h₂ := (hv.mul hp).add ((Whole.num 2).mul (hr.mul hq))
  convert ((Whole.num 4).mul (h₁.pow 3)).add ((hr.mul hp).mul
    (((hr.mul hp).pow 2).add ((Whole.num 3).mul (h₂.pow 2)))) using 1
  unfold E Flux.cubic
  simp only [map_pow,map_mul]
  norm_num
  ring

theorem Envelope.mass (s : Envelope l m a r N)
    (hp : mass 1 P ≤ N^5100000) (hq : mass 1 Q ≤ N^5100000) :
    mass 1 (C (r^3)*E l m P Q) ≤ N^34000000 := by
  rw [map_pow]
  have hu := (Cap.C s.bound).pow 3
  have hv := Cap.cubic s.big s.left s.right hp hq
  exact (hu.mul hv).mono s.one (by decide)

theorem Envelope.nonzero (s : Envelope l m a r N) (g : Huge N k)
    (hz : k*|z| ≤ N) : (D l m).eval z ≠ 0 := by
  have h₀ : r^3*(D l m).eval 0 ∈ ZQ := by
    have h := ZQ.mul_mem (show (16:ℚ)∈ZQ by simp)
      (ZQ.sub_mem (ZQ.pow_mem s.clear 3)
      (ZQ.mul_mem (show (4:ℚ)∈ZQ by simp) (ZQ.pow_mem s.rl 3)))
    convert h using 1
    simp [D,discr]
    ring
  have e := int_abs h₀ (mul_ne_zero (pow_ne_zero _ s.rne) (regular l m))
  rw [abs_mul,abs_pow] at e
  intro h
  have h₁ := (eval_mass zero_le_one (g.tiny hz) (D l m).divX).trans
    ((mass_drop _).trans s.dm)
  have h₂ := congrArg (Polynomial.eval z) (divX_mul_X_add (D l m))
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,h] at h₂
  have h₃ : |(D l m).eval 0| = |z| * |(D l m).divX.eval z| := by
    rw [show (D l m).eval 0=-(z*(D l m).divX.eval z) by linarith,abs_neg,abs_mul]
  rw [h₃] at e
  apply (g.low (show 5≤100000000 by decide)).not_ge
  apply le_trans (le_mul_of_one_le_right g.pos.le e)
  rw [show k*(|r| ^3*(|z| * |(D l m).divX.eval z|)) =
    |r| ^3*(k*|z| * |(D l m).divX.eval z|) by ring]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) s.bound 3)
    (mul_le_mul hz h₁ (abs_nonneg _) s.pos.le)
    (by have := g.pos; positivity) (by have := s.pos; positivity)).trans (le_of_eq (by ring))

#print axioms Envelope.cubic
#print axioms Envelope.mass
#print axioms Envelope.nonzero


end
end Flux

end ThreeCubesResearch.QC
