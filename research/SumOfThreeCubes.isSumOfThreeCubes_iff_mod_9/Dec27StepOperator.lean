import Dec27StepWeights

/-! Frobenius and differentiation of the monomials in the auxiliary polynomial. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {p m a b : ℕ}

def auxTerm (p m : ℕ) (x : K) (f : K[X]) (i : Slot a b) :=
  (X-C x)^i.2.2.val * ((X-C x)^p)^i.2.1.val * f^(m*i.1.val)

theorem aux_ne (x : K) (f : K[X]) (hm : p=3*m+1) (ha : 3*a+12<p)
    (hf : f≠0) (he : f.natDegree≤6) (hx : ¬3∣rootMultiplicity x f)
    (c : Slot a b → K) (hc : c≠0) :
    (∑ i, C (c i)*auxTerm p m x f i) ≠ 0 := by
  refine mult_sum x _ _ ?_ ?_ hc
  · intro i
    unfold auxTerm
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x))
      (pow_ne_zero _ (pow_ne_zero _ (X_sub_C_ne_zero x)))) (pow_ne_zero _ hf)
  · have h : (fun i : Slot a b => rootMultiplicity x (auxTerm p m x f i)) =
        weight p m (rootMultiplicity x f) := by
      funext i
      have h1 := pow_ne_zero i.2.2.val (X_sub_C_ne_zero x)
      have h2 := pow_ne_zero i.2.1.val (pow_ne_zero p (X_sub_C_ne_zero x))
      unfold auxTerm weight
      rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ hf)),
        rootMultiplicity_mul (mul_ne_zero h1 h2),mult_power hf,
        mult_power (pow_ne_zero _ (X_sub_C_ne_zero x)),mult_power (X_sub_C_ne_zero x),
        mult_power (X_sub_C_ne_zero x),rootMultiplicity_X_sub_C_self]
      ring
    rw [h]
    exact weight_inj hm ha ((mult_le hf _).trans he) hx

theorem op_iterate_sum {ι : Type*} [Fintype ι] (f : K[X]) (P : ι → K[X]) (c : ι → K) (k : ℕ) :
    (op f)^[k] (∑ i, C (c i) * P i) = ∑ i, C (c i) * ((op f)^[k] (P i)) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [op,derivative_sum,derivative_C_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Function.iterate_succ_apply']
    unfold op
    ring

def twist (f : K[X]) (l : ℕ) (Q : K[X]) :=
  f*derivative Q+C (l:K)*derivative f*Q

private theorem op_step (f Q R : K[X]) (l : ℕ) (hr : derivative R=0) :
    op f (Q*R*f^l)=twist f l Q*R*f^l := by
  unfold op twist
  rw [derivative_mul,derivative_mul,derivative_pow,hr]
  cases l with
  | zero => simp [mul_assoc]
  | succ j =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

def lowTerm (m : ℕ) (f : K[X]) (x u : K) (k : ℕ) (i : Slot a b) :=
  (twist f (m*i.1.val))^[k] ((X-C x)^i.2.2.val) * (X-C x)^i.2.1.val * C (u^i.1.val)

theorem eval_op_term [Fact p.Prime] (f : (ZMod p)[X]) (x u y : ZMod p) (k : ℕ) (i : Slot a b)
    (h : f.eval y ^ m = u) :
    ((op f)^[k] (auxTerm p m x f i)).eval y = (lowTerm m f x u k i).eval y := by
  have hz : derivative (((X-C x)^p)^i.2.1.val)=0 := by
    rw [derivative_pow,derivative_pow,CharP.cast_eq_zero (ZMod p) p,map_zero]
    simp
  have he : (op f)^[k] (auxTerm p m x f i) =
      (twist f (m*i.1.val))^[k] ((X-C x)^i.2.2.val) * ((X-C x)^p)^i.2.1.val * f^(m*i.1.val) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,op_step _ _ _ _ hz,Function.iterate_succ_apply']
  rw [he]
  simp only [lowTerm,eval_mul,eval_pow,eval_C,ZMod.pow_card,pow_mul,h]

#print axioms aux_ne
#print axioms eval_op_term
end
end ThreeCubesResearch.CubicStep
