import Dec29ICNTorusPackets

/-! The first transverse equation after clearing both Laurent expressions by X^M. -/
namespace ThreeCubesResearch.ICN.Torus
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def initial (P Q : K[X]) (b d : ℤ) (M : ℕ) (c : K) : Prop :=
  (b:K[X])*P*(X*derivative Q)-((b:K[X])-3*(d:K[X]))*Q*(X*derivative P)-
  3*(d:K[X])*(M:K[X])*P*Q=C c*P^2

private theorem deriv_at (A : K[X]) (a : K) (l : ℕ) :
    (X-C a)*derivative ((X-C a)^l*A)=(X-C a)^l*((l:K[X])*A+(X-C a)*derivative A) := by
  cases l with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_pow,derivative_X_sub_C,Nat.succ_sub_one,map_natCast,pow_succ]
    ring

theorem finite_order {A B : K[X]} {M j p : ℕ} {b d : ℤ} {c a : K}
    (nz : a≠0) (an : eval a A ≠0) (bn : eval a B≠0)
    (h : initial ((X-C a)^(j+p)*A) ((X-C a)^j*B) b d M c) :
    b*p=3*d*(j+p) := by
  let U:=X-C a
  have un : U≠0 := X_sub_C_ne_zero _
  have e : (b:K[X])*A*X*((j:K[X])*B+U*derivative B)-
      ((b:K[X])-3*(d:K[X]))*B*X*(((j:K[X])+(p:K[X]))*A+U*derivative A)-
      3*(d:K[X])*(M:K[X])*U*A*B=C c*U*U^p*A^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j+p) un) (pow_ne_zero j un))
    have r:=deriv_at A a (j+p)
    rw [Nat.cast_add] at r
    unfold initial at h
    dsimp [U] at *
    rw [pow_add] at h r ⊢
    linear_combination (X-C a)*h -
      (b:K[X])*((X-C a)^j*(X-C a)^p*A)*X*deriv_at B a j +
      ((b:K[X])-3*(d:K[X]))*((X-C a)^j*B)*X*r
  have v:=congrArg (eval a) e
  simp only [U,eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_natCast,eval_intCast,
    eval_ofNat,sub_self,zero_mul,mul_zero,add_zero,sub_zero] at v
  apply Int.cast_injective (α:=K)
  push_cast
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero an bn) nz)
  linear_combination -v

theorem zero_order {A B : K[X]} {M j p : ℕ} {b d : ℤ} {c : K}
    (an : eval 0 A ≠0) (bn : eval 0 B≠0) (bp : 0<b) (dp : 0<d) (pp : 0<p)
    (ord : j+p≤ M) (h : initial (X^(j+p)*A) (X^j*B) b d M c) : False := by
  have e : (b:K[X])*A*((j:K[X])*B+X*derivative B)-
      ((b:K[X])-3*(d:K[X]))*B*(((j:K[X])+(p:K[X]))*A+X*derivative A)-
      3*(d:K[X])*(M:K[X])*A*B=C c*X^p*A^2 := by
    have r:=deriv_at A 0 (j+p)
    have s:=deriv_at B 0 j
    rw [Nat.cast_add] at r
    simp only [map_zero,sub_zero] at r s
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j+p) X_ne_zero) (pow_ne_zero j X_ne_zero))
    unfold initial at h
    rw [pow_add] at h r ⊢
    linear_combination h-(b:K[X])*(X^j*X^p*A)*s+
      ((b:K[X])-3*(d:K[X]))*(X^j*B)*r
  have v:=congrArg (eval 0) e
  simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_natCast,eval_intCast,
    eval_ofNat,eval_pow,zero_pow pp.ne',zero_mul,mul_zero,add_zero] at v
  have k : b*p+3*d*(M-(j:ℤ)-p)=0 := by
    apply Int.cast_injective (α:=K)
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero an bn)
    linear_combination -v
  have t : 0≤3*d*(M-(j:ℤ)-p) :=
    mul_nonneg (by positivity) (by omega)
  have z : 0<b*(p:ℤ) := by positivity
  omega

#print axioms finite_order
#print axioms zero_order
end ThreeCubesResearch.ICN.Torus
