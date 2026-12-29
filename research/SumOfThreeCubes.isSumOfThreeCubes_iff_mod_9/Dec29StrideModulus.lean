import Dec29StrideBits

/-! An explicit modulus between two to the j and four to the j, divisible by growing powers of every prime. -/
namespace ThreeCubesResearch.Stride

def jump (k : ℕ) := 2*(padicValNat 2 k+1)

def modulus : ℕ → ℕ
  | 0 => 1
  | j+1 => modulus j * jump (j+1)

theorem modulus_pos (k : ℕ) : 0 < modulus k := by
  induction k with
  | zero => decide
  | succ k ih => rw [modulus,jump];positivity

theorem modulus_dvd {i k : ℕ} (l : i≤ k) : modulus i ∣ modulus k := by
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [modulus]
    exact ih.trans (dvd_mul_right _ _)

theorem dyadic (j : ℕ) : 2^j ∣ modulus j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [modulus,pow_succ]
    exact mul_dvd_mul ih (dvd_mul_right _ _)

theorem upper (j : ℕ) : modulus j ≤ 2^(2*j) := by
  have f (k : ℕ) : modulus k ≤ 2^(k+padicValNat 2 k.factorial) := by
    induction k with
    | zero => simp [modulus]
    | succ k ih =>
      have add : padicValNat 2 (k+1)+1 ≤ 2^(padicValNat 2 (k+1)) := Nat.lt_two_pow_self
      rw [modulus,jump,Nat.factorial_succ,padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
      refine (Nat.mul_le_mul ih (Nat.mul_le_mul_left 2 add)).trans ?_
      rw [←pow_succ',←pow_add]
      exact le_of_eq (congrArg (fun r : ℕ => 2^r) (by omega))
  exact (f j).trans (pow_le_pow_right₀ (by decide) (by have := padicValNat_factorial_le 2 j;omega))

theorem jump_le (j : ℕ) : jump (j+1) ≤ 2*(j+1) := by
  have d : 2^(padicValNat 2 (j+1)) ∣ j+1 := pow_padicValNat_dvd
  exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self.trans_le (Nat.le_of_dvd (by omega) d))

theorem slot (p j : ℕ) :
    p+1 ∣ jump ((2*j+1)*2^p) := by
  have odd : ¬2 ∣ (2*j+1:ℕ) := by omega
  rw [jump,padicValNat.mul (by omega) (by positivity),padicValNat.eq_zero_of_not_dvd odd,
    padicValNat.prime_pow,zero_add]
  exact dvd_mul_left _ _

theorem every (p k : ℕ) : (p+1)^(k/2^(p+1)) ∣ modulus k := by
  have e (j : ℕ) : (p+1)^j ∣ modulus (j*2^(p+1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let r := (2*j+1)*2^p
      have pos : 0 < r := by unfold r;positivity
      have a : j*2^(p+1) ≤ r-1 := by
        have h : j*2^(p+1) < r := by
          rw [pow_succ',←mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity : 0 < 2^p)
        omega
      have b : r ≤ (j+1)*2^(p+1) := by
        rw [pow_succ',←mul_assoc]
        exact Nat.mul_le_mul_right (2^p) (by omega)
      refine dvd_trans ?_ (modulus_dvd b)
      have v : modulus r=modulus (r-1)*jump r := by
        conv => lhs;rw [←Nat.sub_add_cancel pos,modulus]
        rw [Nat.sub_add_cancel pos]
      rw [v,pow_succ]
      exact mul_dvd_mul (ih.trans (modulus_dvd a)) (slot _ _)
  exact (e _).trans (modulus_dvd (Nat.div_mul_le_self _ _))

#print axioms upper
#print axioms every

end ThreeCubesResearch.Stride
