import Dec29RootBarrierGain

/-! Choosing integral exponents strictly below the positive root of twice x squared plus twice x equals one. -/
namespace ThreeCubesResearch.RootBarrier

structure Rates (a b h k : ℕ) : Prop where
  less : 2*a< b
  hp : 0< h
  hk : h≤ k
  small : 2*(h+k)*a< k*b
  large : (2*(h+k)+k)*a<(h+k)*b

theorem rates {a b : ℕ} (d : 2*a*(a+b)< b^2) : ∃ h k : ℕ, Rates a b h k := by
  have l : 2*a< b := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right b bad]
  by_cases w : 4*a< b
  · exact ⟨1,1,l,by decide,by decide,by omega,by omega⟩
  have p : 0< a := by omega
  let k := 2*(a+1)*a+1
  let h := (a+1)*b-k
  have e : k<(a+1)*b := by
    unfold k
    nlinarith [Nat.mul_le_mul_left (a+1) (show 2*a+1≤ b by omega)]
  have f : h+k=(a+1)*b := Nat.sub_add_cancel e.le
  exact ⟨h,k,l,by omega,by
    have u := Nat.mul_le_mul_left (a+1) (show b≤4*a by omega)
    unfold k at *
    nlinarith,by rw [f];unfold k;nlinarith,
    by
      rw [f]
      have z := Nat.mul_le_mul_left (a+1) (show 2*a*(a+b)+1≤ b^2 by omega)
      unfold k
      nlinarith⟩

theorem larger_exp (A d p : ℕ) (hp : 1< p) :
    ∃ t : ℕ, A*(t+1)^d< p^t := by
  let k := A+2*d+1
  let t := 2^(2*k)
  have q : A+(2*k+1)*d < t := by
    have hh := Nat.two_mul_sq_add_one_le_two_pow_two_mul k
    unfold t
    unfold k at *
    nlinarith
  have y : t+1≤2^(2*k+1) := by
    rw [pow_succ]
    change t+1≤ t*2
    have : 0< t := by unfold t;positivity
    omega
  refine ⟨t,?_⟩
  calc
    _ ≤ 2^A * (2^(2*k+1))^d :=
      Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left y d)
    _ = 2^(A+(2*k+1)*d) := by rw [←pow_mul,←pow_add]
    _ < 2^t := Nat.pow_lt_pow_right (by decide) q
    _ ≤ p^t := Nat.pow_le_pow_left (by omega) _

#print axioms rates
#print axioms larger_exp

end ThreeCubesResearch.RootBarrier
