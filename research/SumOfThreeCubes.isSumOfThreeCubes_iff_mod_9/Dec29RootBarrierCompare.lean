import Dec29RootBarrierPowers

/-! The same power saving follows from each of the three possible gradient vectors. -/
namespace ThreeCubesResearch.RootBarrier

variable {a b h k E B g S x M : ℕ}

theorem Rates.price (r : Rates a b h k) (_m : 0< M) (p : 0< x)
    (size : B=M*x^(2*(h+k))) :
    x*B^a≤ M^a*(x^k)^b ∧ x*(x^k*B)^a≤ M^a*(x^k*x^h)^b := by
  subst B
  constructor
  · rw [mul_pow,←pow_mul,←pow_mul,show x*(M^a*x^(2*(h+k)*a))=M^a*(x^(2*(h+k)*a)*x) by ring,
      ←pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p r.small)
  · rw [show x^k*(M*x^(2*(h+k)))=M*x^(2*(h+k)+k) by rw [pow_add];ring,
      show x^k*x^h=x^(h+k) by rw [pow_add];ring,
      mul_pow,←pow_mul,←pow_mul,
      show x*(M^a*x^((2*(h+k)+k)*a))=M^a*(x^((2*(h+k)+k)*a)*x) by ring,←pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p r.large)

theorem Rates.scale (r : Rates a b h k) (p : 0< x) (m : 0< M)
    (size : B=M*x^(2*(h+k))) (pe : 0< E) (e : range E B (x^h) (x^k) g S) :
    x*(g*B)^a≤ M^a*(g*S)^b := by
  obtain ⟨y,z⟩ := r.price m p size
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨l,_,rfl⟩
  · rw [mul_one,mul_pow]
    have hb : x≤ B := by
      rw [size]
      exact (Nat.le_self_pow (by have := r.hp;omega) x).trans
        (Nat.le_mul_of_pos_left _ m)
    have fg : B≤1+E*B := (Nat.le_mul_of_pos_left _ pe).trans (by omega)
    let g := 1+E*B
    have pg : 0< g := by unfold g;omega
    calc
      _ ≤ g*(g^a*g^a) := by unfold g;gcongr;omega
      _ = g^(2*a+1) := by rw [two_mul,pow_succ,pow_add];ring
      _ ≤ g^b := Nat.pow_le_pow_right pg r.less
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  · simpa using y
  · have t : a≤ b := by have := r.less;omega
    have ez : x*B^a ≤ M^a*((x^k)^(b-a)*(x^h)^b) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0<(x^k)^a)
      rw [mul_pow,mul_pow,show (x^k)^b=(x^k)^(b-a)*(x^k)^a by rw [←pow_add,Nat.sub_add_cancel t]] at z
      linarith
    have w := ez.trans (Nat.mul_le_mul_left (M^a)
      (Nat.mul_le_mul_right ((x^h)^b) (Nat.pow_le_pow_left l (b-a))))
    rw [mul_pow,mul_pow,show g^b=g^(b-a)*g^a by rw [←pow_add,Nat.sub_add_cancel t]]
    linarith [Nat.mul_le_mul_right (g^a) w]

#print axioms Rates.scale

end ThreeCubesResearch.RootBarrier
