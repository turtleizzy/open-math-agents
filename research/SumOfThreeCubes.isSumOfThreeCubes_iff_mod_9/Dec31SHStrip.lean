import Dec31SHUnit

/-! After removing common factors, the polar expression retains all but at most one digit of the shared order. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


theorem peel (hp : Nat.Prime p) (d : 3 ≤ w)
    (e : (p:ℤ)^w ∣ p^3*n-(p*a)^3) : (p:ℤ)^(w-3) ∣ n-a^3 := by
  rw [mul_pow,←mul_sub] at e
  apply (mul_dvd_mul_iff_left (pow_ne_zero 3 (nat_prime hp).ne_zero)).mp
  rw [←pow_add,Nat.add_sub_of_le d]
  exact e

theorem polar_order (hp : Nat.Prime p) (c : ¬(p:ℤ)^(3*(s+1)) ∣ n)
    (l : (p:ℤ)^(s+1) ∣ x-a) (v : (p:ℤ)^w ∣ n-a^3) (u : (p:ℤ)^w ∣ n-x^3) :
    (p:ℤ)^w ∣ p*(n-a^2*x) := by
  induction s using Nat.strong_induction_on generalizing n a x w with
  | h s ih =>
    have r := (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero s)).trans l
    by_cases g : (p:ℤ) ∣ a
    · have t : (p:ℤ) ∣ x := by simpa using dvd_add r g
      obtain ⟨b,rfl⟩ := g
      obtain ⟨y,rfl⟩ := t
      by_cases m : w ≤ 3
      · rw [show (p:ℤ)*(n-(p*b)^2*(p*y)) =
          p*(n-(p*b)^3)+p^3*(p*(b^3-b^2*y)) by ring]
        exact dvd_add (dvd_mul_of_dvd_right v _)
          (dvd_mul_of_dvd_left (pow_dvd_pow _ m) _)
      have a0 : (p:ℤ)^3 ∣ n := by
        have e := (pow_dvd_pow (p:ℤ) (by omega : 3 ≤ w)).trans v
        simpa using dvd_add e (pow_dvd_pow_of_dvd (dvd_mul_right (p:ℤ) b) 3)
      obtain ⟨k,rfl⟩ := a0
      have n0 : 0 < s := by
        by_contra! z
        apply c
        rw [Nat.eq_zero_of_le_zero z]
        exact dvd_mul_right _ _
      have t₀ : ¬(p:ℤ)^(3*(s-1+1)) ∣ k := by
        intro f
        apply c
        rw [show 3*(s+1)=3+3*(s-1+1) by omega,pow_add]
        exact mul_dvd_mul_left _ f
      have m₀ : (p:ℤ)^(s-1+1) ∣ y-b := by
        rw [←mul_sub,pow_succ'] at l
        rw [Nat.sub_add_cancel n0]
        exact (mul_dvd_mul_iff_left (nat_prime hp).ne_zero).mp l
      have h := ih (s-1) (by omega) t₀ m₀ (peel hp (by omega) v) (peel hp (by omega) u)
      have e := mul_dvd_mul_left ((p:ℤ)^3) h
      rw [←pow_add,Nat.add_sub_of_le (by omega : 3 ≤ w)] at e
      rw [show (p:ℤ)*(p^3*k-(p*b)^2*(p*y))=p^3*(p*(k-b^2*y)) by ring]
      exact e
    have h : (p:ℤ)^w ∣ x^3-a^3 := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub v u
    have k := unit_prod hp g r h
    rw [show (p:ℤ)*(n-a^2*x)=p*(n-a^3)-a^2*(p*(x-a)) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right k _)

#print axioms polar_order

end
end ThreeCubesResearch.Shared
