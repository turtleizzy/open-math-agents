import Dec30QCFluxLarge
import Dec30QCFluxMonomial

/-! Discrete lower bounds for integral evaluations, including the extra factor on short rows. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem Whole.eval (hp : Whole P) (hd : P.natDegree ≤ d)
    (hc : c∈ZQ) (hk : k∈ZQ) (hk' : k≠0) :
    k^d*P.eval (c/k)∈ZQ := by
  rw [eval_eq_sum,Polynomial.sum,Finset.mul_sum]
  refine ZQ.sum_mem fun i hi => ?_
  have he := (le_natDegree_of_mem_supp i hi).trans hd
  rw [div_pow,show d=i+(d-i) by omega,pow_add]
  convert ZQ.mul_mem (ZQ.mul_mem (hp i) (ZQ.pow_mem hc i)) (ZQ.pow_mem hk (d-i)) using 1
  field_simp

theorem discrete (hp : Whole P) (hq : Whole Q)
    (dp : P.natDegree ≤ d) (dq : Q.natDegree ≤ d)
    (hc : c∈ZQ) (hk : k∈ZQ) (hk' : k≠0)
    (hi : p∈ZQ) (hj : q∈ZQ) (hn : q≠0)
    (ne : P.eval (c/k)≠p/q*Q.eval (c/k)) :
    1 ≤ |k| ^d*|q| * |P.eval (c/k)-p/q*Q.eval (c/k)| := by
  have hh : k^d*q*(P.eval (c/k)-p/q*Q.eval (c/k))∈ZQ := by
    convert ZQ.sub_mem (ZQ.mul_mem (hp.eval dp hc hk hk') hj)
      (ZQ.mul_mem (hq.eval dq hc hk hk') hi) using 1
    field_simp
  rw [← abs_pow,← abs_mul,← abs_mul]
  exact int_abs hh (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk') hn) (sub_ne_zero.mpr ne))

theorem sharp (hp : Whole P) (hq : Whole Q)
    (dp : P.natDegree ≤ d) (dq : Q.natDegree < d)
    (hc : c∈ZQ) (hk : k∈ZQ) (hk' : k≠0)
    (hi : p∈ZQ) (ht : t∈ZQ) (eq : q=k*t) (hn : q≠0)
    (ne : P.eval (c/k)≠p/q*Q.eval (c/k)) :
    |k| ≤ |k| ^d*|q| * |P.eval (c/k)-p/q*Q.eval (c/k)| := by
  have hh : k^(d-1)*q*(P.eval (c/k)-p/q*Q.eval (c/k))∈ZQ := by
    convert ZQ.sub_mem (ZQ.mul_mem (hp.eval dp hc hk hk') ht)
      (ZQ.mul_mem (hq.eval (show Q.natDegree ≤ d-1 by omega) hc hk hk') hi) using 1
    conv_rhs => rw [show k^d=k^(d-1)*k by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    field_simp
    rw [eq]
    ring
  have h := int_abs hh (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk') hn) (sub_ne_zero.mpr ne))
  rw [abs_mul,abs_mul,abs_pow] at h
  simpa only [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d),mul_one]
    using mul_le_mul_of_nonneg_left h (abs_nonneg k)

#print axioms Whole.eval
#print axioms discrete
#print axioms sharp


end
end Flux

end ThreeCubesResearch.QC
