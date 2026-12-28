import Mathlib

/-! Three-adic divisibility for the three moving flex pencils. -/
namespace ThreeCubesResearch.ID.FlexThree

variable {n a b c d : ℤ}

private theorem cancellation_base (hn : 3∣n) (hn' : ¬9∣n)
    (h : 9∣n*d^3-c^3) : 3∣c ∧ 3∣d := by
  have hn3 : 3∣n*d^3 := dvd_mul_of_dvd_left hn _
  have hc : 3∣c := Int.prime_three.dvd_of_dvd_pow (n:=3) (by omega)
  refine ⟨hc,?_⟩
  obtain ⟨x,rfl⟩ := hc
  have hd : 9∣n*d^3 := by
    have hv : 9∣(3*x)^3 := ⟨3*x^3,by ring⟩
    omega
  obtain ⟨m,rfl⟩ := hn
  have hmd : 3 ∣ m*d^3 := by
    rw [mul_assoc] at hd
    omega
  rcases Int.prime_three.dvd_or_dvd hmd with hm|hd'
  · omega
  · exact Int.prime_three.dvd_of_dvd_pow hd'

theorem cancellation (hn : 3∣n) (hn' : ¬9∣n)
    (j : ℕ) (h : (3:ℤ)^j∣n*d^3-c^3) : (3:ℤ)^j∣n*d^3 := by
  induction j using Nat.strong_induction_on generalizing c d with
  | h j ih =>
    match j with
    | 0 => simp
    | 1 => simpa using dvd_mul_of_dvd_left hn (d^3)
    | 2 =>
      obtain ⟨_,x,rfl⟩ := cancellation_base hn hn' (by norm_num at h; exact h)
      exact ⟨3*n*x^3,by ring⟩
    | k+3 =>
      rw [pow_add] at h ⊢
      have h9 : 9∣n*d^3-c^3 :=
        dvd_trans (dvd_mul_of_dvd_right (by decide : (9:ℤ)∣3^3) _) h
      obtain ⟨⟨x,rfl⟩,y,rfl⟩ := cancellation_base hn hn' h9
      have h' : (3:ℤ)^k ∣ n*y^3-x^3 := by
        rw [show n*(3*y)^3-(3*x)^3 = (n*y^3-x^3)*3^3 by ring] at h
        exact (mul_dvd_mul_iff_right (by norm_num : (3:ℤ)^3 ≠ 0)).mp h
      rw [show n*(3*y)^3=n*y^3*3^3 by ring]
      exact mul_dvd_mul (ih k (by omega) h') dvd_rfl

private theorem cases9 (x : ℤ) :
    (x%3=0 ∧ x^3%9=0) ∨ (x%3=1 ∧ x^3%9=1) ∨ (x%3=2 ∧ x^3%9=8) := by
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h
  · obtain ⟨k,rfl⟩ : 3∣x := by omega
    have hv : 9∣(3*k)^3 := ⟨3*k^3,by ring⟩
    omega
  · obtain ⟨k,hk⟩ : 3∣x-1 := by omega
    have hv : 9∣x^3-1 := ⟨3*k^3+3*k^2+k,by rw [show x=3*k+1 by omega]; ring⟩
    omega
  · obtain ⟨k,hk⟩ : 3∣x+1 := by omega
    have hv : 9∣x^3+1 := ⟨3*k^3-3*k^2+k,by rw [show x=3*k-1 by omega]; ring⟩
    omega

theorem pole (he : a^3+b^3+c^3=n*d^3)
    (hp : ¬ (3∣a ∧ 3∣b ∧ 3∣c)) (hd : 3∣d) : ¬ 3∣a-b := by
  have hv : 9∣n*d^3 := by
    obtain ⟨k,rfl⟩ := hd
    exact ⟨3*n*k^3,by ring⟩
  have ha := cases9 a
  have hb := cases9 b
  have hc := cases9 c
  omega

theorem integral (hn : 3∣n) (hn' : ¬9∣n)
    (he : a^3+b^3+c^3=n*d^3) (hd : ¬3∣d) :
    3∣a-b ∧ ¬3∣a+b ∧ ¬9∣(a+b)^3+4*c^3 := by
  have hv : 3∣n*d^3 := dvd_mul_of_dvd_left hn _
  have hw : ¬9∣n*d^3 := by
    intro h
    exact hd (cancellation_base (c:=0) hn hn' (by simpa using h)).2
  have ha := cases9 a
  have hb := cases9 b
  have hc := cases9 c
  have hs := cases9 (a+b)
  omega


theorem thresholds (hn : 3∣n) (hn' : ¬9∣n)
    (he : a^3+b^3+c^3=n*d^3) (hp : ¬ (3∣a ∧ 3∣b ∧ 3∣c))
    (t : ℤ) (ht : t=4*n*d^3-(a+b)^3 ∨ t=(a+b)^3 ∨ t=(a+b)^3+4*c^3) :
    (3∣d → ¬3∣a-b ∧ ∀ j : ℕ, (3:ℤ)^j∣a+b → (3:ℤ)^j∣t) ∧
    (¬3∣d → 27∣3*(a+b)*(a-b)^2 ∧ ¬9∣t) := by
  constructor
  · intro hd
    refine ⟨pole he hp hd,?_⟩
    intro j hj
    have hx : (3:ℤ)^j∣n*d^3-c^3 := by
      apply dvd_trans hj
      exact ⟨a^2-a*b+b^2,by rw [←he]; ring⟩
    have hy := cancellation hn hn' j hx
    have hz : (3:ℤ)^j∣c^3 := by
      simpa using dvd_sub hy hx
    have hs : (3:ℤ)^j∣(a+b)^3 := dvd_pow hj (by decide)
    rcases ht with rfl|rfl|rfl
    · rw [mul_assoc]
      exact dvd_sub (dvd_mul_of_dvd_right hy _) hs
    · exact hs
    · exact dvd_add hs (dvd_mul_of_dvd_right hz _)
  · intro hd
    obtain ⟨⟨i,hi⟩,hs,ht'⟩ := integral hn hn' he hd
    refine ⟨⟨(a+b)*i^2,by rw [hi]; ring⟩,?_⟩
    have hn3 : 3∣4*n*d^3 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hn _) _
    have hs3 : ¬3∣(a+b)^3 := fun h => hs (Int.prime_three.dvd_of_dvd_pow h)
    rcases ht with rfl|rfl|rfl <;> omega

#print axioms thresholds
#print axioms cancellation
#print axioms pole
#print axioms integral
end ThreeCubesResearch.ID.FlexThree
