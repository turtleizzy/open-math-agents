import Dec30SCritCube

/-! Dyadic estimates for the triangular ratios in the switching count. -/
namespace ThreeCubesResearch.SCrit.Count

variable {x y t A B a b d l : ℕ}

theorem choose_weight (step : x * 2^a ≤ (y+1-t) * 2^b) :
    x.choose t * 2^(a*t) ≤ y.choose t * 2^(b*t) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← mul_assoc,← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose,Nat.pow_mul,Nat.pow_mul]
  calc
    _ ≤ x^t * (2^a)^t := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)
    _ = (x * 2^a)^t := (mul_pow _ _ _).symm
    _ ≤ ((y+1-t) * 2^b)^t := Nat.pow_le_pow_left step _
    _ = (y+1-t)^t * (2^b)^t := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial _ _)

theorem scale (c : ℕ) (step : x * 2^a ≤ (y+1-t) * 2^b)
    (pos : t ≤ y) (balance : A + b*t ≤ B + a*t) :
    (c * x.choose t / y.choose t) * 2^A ≤ c * 2^B := by
  have u := choose_weight step
  have e := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) balance
  rw [pow_add,pow_add] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (a*t))
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos pos)
  calc
    _ = ((c*x.choose t/y.choose t)*y.choose t) * 2^A * 2^(a*t) := by ring
    _ ≤ (c*x.choose t) * 2^A * 2^(a*t) := by
       exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = c*2^A * (x.choose t * 2^(a*t)) := by ring
    _ ≤ c*2^A * (y.choose t * 2^(b*t)) := Nat.mul_le_mul_left _ u
    _ = c*y.choose t * (2^A * 2^(b*t)) := by ring
    _ ≤ c*y.choose t * (2^B * 2^(a*t)) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

theorem light_cost (hd : d = 8*l) (bound : A ≤ l) :
    3^d / 2^(d-2*l) * 2^A ≤ 2^d := by
  subst d
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (8*l-2*l))
  calc
    _ = (3^(8*l) / 2^(8*l-2*l) * 2^(8*l-2*l)) * 2^A := by ring
    _ ≤ 3^(8*l) * 2^A := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ 3^(8*l) * 2^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bound)
    _ = (3^8 * 2)^l := by rw [Nat.pow_mul,mul_pow]
    _ ≤ (2^14)^l := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← Nat.pow_mul,← pow_add,show 14*l = 8*l+(8*l-2*l) by omega]

structure Price (b : Sizes) (d K L : ℕ) : Prop where
  a : 3^d / 2^(d-2*b.l) * 2^(K+3) ≤ 2^d
  weak : ∀ y, (y * d.choose b.t / b.l.choose b.t) * 2^(K+3) ≤ y * 2^L
  strong : ∀ y, (y * d.choose b.j / b.R.choose b.j) * 2^(K+3) ≤ y * 2^L
  rev : (2^d * (b.R+b.k).choose b.k / b.l.choose b.k) * 2^(K+3) ≤ 2^d

theorem Price.bound {b : Sizes} {K L : ℕ} (p : Price b d K L) (y : ℕ) :
    2 * cost b d y * 2^(K+1) ≤ 2^d + y * 2^L := by
  have a := p.a
  have w := p.weak y
  have s := p.strong y
  have r := p.rev
  unfold cost
  rw [pow_add] at a w s r ⊢
  linarith

#print axioms choose_weight
#print axioms scale
#print axioms light_cost
#print axioms Price.bound

end ThreeCubesResearch.SCrit.Count
