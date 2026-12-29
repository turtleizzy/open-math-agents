import Dec29StrideModulus

/-! Bound the part supported on large primes by the valuation of a smaller factorial. -/
namespace ThreeCubesResearch.Splice

open Stride

/-- Extract from N the part supported on the primes of D. -/
theorem separate (D N : ℕ) (h : 0< N) :
    ∃ g b : ℕ, g*b=N ∧ D.Coprime g ∧ ∃ k : ℕ, b ∣ D^k := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases c : D.Coprime N
    · exact ⟨N,1,mul_one _,c,0,one_dvd _⟩
    let a := D.gcd N
    have q : 0< a := Nat.gcd_pos_of_pos_right _ h
    have t : 1< a := by unfold Nat.Coprime at c;unfold a at *;omega
    have u : a∣N := Nat.gcd_dvd_right _ _
    have v := Nat.div_mul_cancel u
    obtain ⟨g,b,m,d,k,l⟩ := ih (N/a) (Nat.div_lt_self h t) (by
      by_contra! r
      rw [Nat.eq_zero_of_le_zero r,zero_mul] at v
      omega)
    exact ⟨g,b*a,by rw [←mul_assoc,m,v],d,k+1,by
      rw [pow_succ]
      exact mul_dvd_mul l (Nat.gcd_dvd_left _ _)⟩

def cost (L j : ℕ) := L*(j/2^L) + padicValNat 2 (j/2^L).factorial

theorem step_cost (L j : ℕ) (d : 2^L∣j+1) :
    cost L (j+1)=cost L j+padicValNat 2 (j+1) := by
  have r := Nat.div_mul_cancel d
  rw [Nat.succ_div,if_pos d] at r
  have v : padicValNat 2 (j+1) = padicValNat 2 (j/2^L+1)+L := by
    conv => lhs;rw [←r,padicValNat.mul (Nat.succ_ne_zero _) (by positivity),padicValNat.prime_pow]
  unfold cost
  rw [Nat.succ_div,if_pos d,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
    v,mul_add,mul_one, Nat.succ_eq_add_one]
  omega

theorem split_jump {L D : ℕ} (j : ℕ) (a : D.Coprime L.factorial) (d : D.Coprime 2) :
    ∃ g b : ℕ, g*b=jump (j+1) ∧ D.Coprime g ∧ (∃ k : ℕ, b∣D^k) ∧
      2^(cost L j)*b ≤ 2^(cost L (j+1)) := by
  by_cases p : 2^L∣j+1
  · obtain ⟨g,b,m,c,u⟩ := separate D (padicValNat 2 (j+1)+1) (by omega)
    refine ⟨2*g,b,by rw [mul_assoc,m];rfl,d.mul_right c,u,?_⟩
    rw [step_cost _ _ p,pow_add]
    have hb : b∣padicValNat 2 (j+1)+1 := ⟨g,by rw [mul_comm,m]⟩
    exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd (by omega) hb).trans Nat.lt_two_pow_self)
  have le : padicValNat 2 (j+1)+1 ≤ L := by
    by_contra! u
    exact p ((pow_dvd_pow 2 (by omega : L ≤ padicValNat 2 (j+1))).trans pow_padicValNat_dvd)
  have e : cost L (j+1)=cost L j := by unfold cost;rw [Nat.succ_div,if_neg p,add_zero]
  exact ⟨_,1,mul_one _,d.mul_right (a.of_dvd_right (Nat.dvd_factorial (by omega) le)),
    ⟨0,one_dvd _⟩,by rw [e,mul_one]⟩

#print axioms separate
#print axioms split_jump

end ThreeCubesResearch.Splice
