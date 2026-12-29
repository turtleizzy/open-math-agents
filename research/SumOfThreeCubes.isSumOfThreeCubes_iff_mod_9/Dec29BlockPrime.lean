import Dec29BlockModulus

/-! Every individual prime contributes at least a quarter of the index in bits at arbitrarily late depths. -/
namespace ThreeCubesResearch.Block

theorem accumulate {p j : ℕ} (hp : 2≤ p) (k : ℕ)
    (h : ∀ i, j≤ i → i< j+k → target i=p) :
    ∃ m : ℕ, piece (j+k)=piece j*p^m ∧ 2^k≤ p^m*p := by
  induction k with
  | zero => exact ⟨0,by simp,by simpa using (by omega : 1≤ p)⟩
  | succ k ih =>
    obtain ⟨m,e,w⟩ := ih (fun i a b => h i a (by omega))
    rw [←Nat.add_assoc,piece,h _ (by omega) (by omega)]
    split
    · refine ⟨m+1,by rw [e,pow_succ,mul_assoc],?_⟩
      rw [pow_succ,pow_succ]
      exact Nat.mul_le_mul w hp
    next v =>
      refine ⟨m,e,?_⟩
      apply le_of_mul_le_mul_left _ (by positivity : 0<2^j)
      calc
        2^j*2^(k+1) = 2^(j+k+1) := by rw [←pow_add,Nat.add_assoc]
        _ ≤ piece (j+k)*p := (lt_of_not_ge v).le
        _ ≤ 2^j*(p^m*p) := by
          rw [e,mul_assoc]
          exact Nat.mul_le_mul_right _ (piece_upper _)

theorem block (p K : ℕ) :
    ∃ j ≥ K, ∀ i, j≤ i → i< j+j → target i=p+1 := by
  let r := (2*K+1)*2^p
  have h : 2*K+1≤ r := Nat.le_mul_of_pos_right _ (by positivity)
  have v : r<2^r := Nat.lt_two_pow_self
  have a : ¬ 2 ∣ 2*K+1 := by omega
  refine ⟨2^r,by omega,?_⟩
  intro i hi u
  have f : Nat.log 2 i=r := Nat.log_eq_of_pow_le_of_lt_pow hi (by rw [pow_succ,mul_two];exact u)
  rw [target,f]
  unfold r
  rw [padicValNat.mul (by omega) (by positivity),padicValNat.eq_zero_of_not_dvd a,
    padicValNat.prime_pow,zero_add]

theorem frequent (p : ℕ) (hp : p.Prime) (K : ℕ) :
    ∃ k ≥ K, ∃ h : ℕ, 2^(k/4) ≤ p^h ∧ p^h ∣ modulus k := by
  have a := hp.two_le
  obtain ⟨j,hj,ok⟩ := block (p-1) (K+2*p)
  have f : ∀ i, j≤ i → i< j+j → target i=p := fun i hi l => (ok i hi l).trans (by omega)
  obtain ⟨m,e,v⟩ := accumulate a j f
  refine ⟨j+j,by omega,m,?_,dvd_mul_of_dvd_right (by rw [e];exact dvd_mul_left _ _) _⟩
  apply le_of_mul_le_mul_right _ (by omega : 0< p)
  calc
    2^((j+j)/4)*p ≤ 2^((j+j)/4)*2^p := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 2^j := by rw [←pow_add];exact pow_le_pow_right₀ (by decide) (by omega)
    _ ≤ p^m*p := v

#print axioms accumulate
#print axioms frequent

end ThreeCubesResearch.Block
