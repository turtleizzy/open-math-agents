import Dec27QuadWeights

/-! Auxiliary vanishing for arbitrary simple roots after base extension. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {p m a b : ℕ}

private theorem advance {x : K} {f P : K[X]} (hf : f.eval x≠0) {j : ℕ}
    (hj : ((j+1:ℕ):K)≠0)
    (h : (X-C x)^(j+1) ∣ P) (h' : (X-C x)^(j+1) ∣ op f P) :
    (X-C x)^(j+2) ∣ P := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨R,hR⟩ := h'
  unfold op at hR
  rw [hQ,derivative_mul,derivative_pow,derivative_sub,derivative_C,derivative_X,
    sub_zero,Nat.add_sub_cancel] at hR
  have e : f*C ((j+1:ℕ):K)*Q+(X-C x)*(f*derivative Q-R)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero j (X_sub_C_ne_zero x))
    linear_combination hR
  have eh := congrArg (eval x) e
  simp only [eval_add,eval_zero,eval_sub,eval_mul,eval_C,eval_X,sub_self,zero_mul,add_zero] at eh
  have h0 : Q.eval x=0 := (mul_eq_zero.mp eh).resolve_left (mul_ne_zero hf hj)
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot x from h0)
  exact ⟨A,by rw [hQ,hA,pow_succ _ (j+1),mul_assoc]⟩

theorem vanish [CharP K p] {x : K} {f : (K)[X]} (hf : f.eval x≠0)
    (l : ℕ) (hl : l≤p) (P : (K)[X]) (h : ∀ j<l, ((op f)^[j] P).eval x=0) :
    (X-C x)^l ∣ P := by
  induction l generalizing P with
  | zero => simp
  | succ l ih =>
    have h1 := ih (by omega) P (fun j hj => h j (by omega))
    have h2 := ih (by omega) (op f P) (fun j hj => by
      rw [←Function.iterate_succ_apply]
      exact h _ (by omega))
    cases l with
    | zero =>
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (h 0 (by decide))
    | succ j =>
      apply advance hf _ h1 h2
      intro hj
      have hv := Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff _ p _).mp hj)
      omega

private theorem op_step (f Q R : K[X]) (l : ℕ) (hr : derivative R=0) :
    op f (Q*R*f^l)=twist f l Q*R*f^l := by
  unfold op twist
  rw [derivative_mul,derivative_mul,derivative_pow,hr]
  cases l with
  | zero => simp [mul_assoc]
  | succ j =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

def lowTerm (p m : ℕ) (f : K[X]) (x u : K) (k : ℕ) (i : Index a b) :=
  (twist f (m*i.1.val))^[k] ((X-C x)^i.2.2.val) * (X-C (x^p))^i.2.1.val * C (u^i.1.val)

theorem eval_op_term [Fact p.Prime] [CharP K p] (f : K[X]) (x u y : K) (k : ℕ) (i : Index a b)
    (h : f.eval y ^ m = u) (hy : y^p=y) :
    ((op f)^[k] (auxTerm p m x f i)).eval y = (lowTerm p m f x u k i).eval y := by
  have hz : derivative (((X-C x)^p)^i.2.1.val)=0 := by
    rw [derivative_pow,derivative_pow,CharP.cast_eq_zero K p,map_zero]
    simp
  have he : (op f)^[k] (auxTerm p m x f i) =
      (twist f (m*i.1.val))^[k] ((X-C x)^i.2.2.val) * ((X-C x)^p)^i.2.1.val * f^(m*i.1.val) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,op_step _ _ _ _ hz,Function.iterate_succ_apply']
  rw [he]
  simp only [lowTerm,eval_mul,eval_pow,eval_C,eval_sub,eval_X,sub_pow_char,pow_mul,h,hy]

#print axioms eval_op_term
#print axioms vanish
end
end ThreeCubesResearch.CubicStep.Quad
