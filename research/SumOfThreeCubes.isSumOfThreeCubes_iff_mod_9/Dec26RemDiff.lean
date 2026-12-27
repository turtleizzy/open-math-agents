import Dec26RemRoot

/-! A root gives coprime values even when the pair sum is even.
Differentiating at the root detects shared primes of F and Z. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

variable {N a b c e s : ℤ}

theorem three_free (h : quartic N a b c e s=0) : ¬3∣s := by
  rintro ⟨r,rfl⟩
  have ht : 9∣3+N^2*(12*a*c+b^2)^3 := by
    let q := 6*N*(2*N*b*c^2+6*a^2*c+a*b^2)+
      r*(12*N^2*c^3+36*N*a*b*c+N*b^3+18*a^3)+
      9*r^2*(6*N*a*c^2+N*b^2*c+3*a^2*b)
    refine ⟨-(2*N*(3*a^2-N*b*c)*(18*N*b*c^3+18*a^2*c^2-6*a*b^2*c-b^4)*r-
      9*(3*a^2-N*b*c)*(-8*N^2*c^4-4*N*a*b*c^2+N*b^3*c+a^2*b^2)*r^2-
      36*(N*c^2+a*b)^3*r^3+2*e*r*q+e^2*r*(9*r^3-4*N)),?_⟩
    unfold quartic Q K at h
    unfold q
    linear_combination h
  have ht' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ht
  push_cast at ht'
  exact (by decide : ∀ u v : ZMod 9, 3+u^2*v^3≠0) _ _ ht'

theorem differential {D Z R : ℤ[X]} (s N : ℤ)
    (h : 3*(X^3-C (12*N))+X*D^2+12*Z^3=(X^3-C (12*N))*R)
    (hr : R.eval s=0) :
    9*s^2+(D.eval s)^2+2*s*D.eval s*(derivative D).eval s+
      36*(Z.eval s)^2*(derivative Z).eval s=(s^3-12*N)*(derivative R).eval s := by
  have ht := congrArg (fun p : ℤ[X] => (derivative p).eval s) h
  simp only [map_add,map_sub,derivative_mul,derivative_X,
    derivative_C,derivative_ofNat,derivative_pow,eval_add,eval_sub,eval_mul,eval_pow,
    eval_C,eval_X,eval_zero,eval_one,eval_ofNat,hr] at ht
  norm_num at ht
  linear_combination ht

theorem obtain_diff (h : quartic N a b c e s=0) :
    ∃ u v w : ℤ, 9*s^2+(Q N a b c s+e*(s^3-12*N))^2+
      2*s*(Q N a b c s+e*(s^3-12*N))*u+36*P N a b c s^2*v=(s^3-12*N)*w := by
  let D := Q (C N) (C a) (C b) (C c) X+C e*(X^3-12*C N)
  let Z := P (C N) (C a) (C b) (C c) X
  let R := quartic (C N) (C a) (C b) (C c) (C e) X
  have hh : 3*(X^3-C (12*N))+X*D^2+12*Z^3=(X^3-C (12*N))*R := by
    rw [show (C (12*N):ℤ[X])=12*C N by simp]
    exact quartic_eq ..
  have hr : R.eval s=0 := by
    simpa only [R,quartic,Q,K,eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat,
      eval_neg] using h
  have hf := differential s N hh hr
  have hd : D.eval s=Q N a b c s+e*(s^3-12*N) := by simp [D,Q]
  have hz : Z.eval s=P N a b c s := by simp [Z,P]
  rw [hd,hz] at hf
  exact ⟨_,_,_,hf⟩

#print axioms three_free
#print axioms differential
#print axioms obtain_diff

end ThreeCubesResearch.CuspRem
