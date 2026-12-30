import Dec30IXCusp

/-! The cusp parameter forces the target to be a cube away from two. -/
namespace ThreeCubesResearch.IX.Defect

variable {p : ℕ} [Fact p.Prime]

private theorem val2 (hp : p ≠ 2) : padicValRat p 2=0 := by
  have h := padicValRat.of_nat (p:=p) (n:=2)
  rw [padicValNat_primes hp] at h
  norm_num at h
  exact h

private theorem val_mod {n k b : ℚ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hk2 : k+2 ≠ 0) (hb : b^3=n*k*(k+2)^2) :
    3*padicValRat p b=padicValRat p n+padicValRat p k+2*padicValRat p (k+2) := by
  have e := congrArg (padicValRat p) hb
  rw [padicValRat.mul (mul_ne_zero hn hk) (pow_ne_zero _ hk2),
    padicValRat.mul hn hk,padicValRat.pow,padicValRat.pow] at e
  norm_num at e
  exact e

theorem odd_prime {n k a b : ℚ} (hp : p ≠ 2) (hn : n ≠ 0)
    (ha : a ≠ 0) (h1 : a^3=n*k^2*(k+1)) (h2 : b^3=n*k*(k+2)^2) :
    (3:ℤ) ∣ padicValRat p n := by
  have hu : n*k^2*(k+1) ≠ 0 := h1 ▸ pow_ne_zero _ ha
  have hk : k ≠ 0 := by intro h; simp [h] at hu
  have hk1 : k+1 ≠ 0 := by intro h; exact hu (by rw [h,mul_zero])
  have he := congrArg (padicValRat p) h1
  rw [padicValRat.mul (mul_ne_zero hn (pow_ne_zero _ hk)) hk1,
    padicValRat.mul hn (pow_ne_zero _ hk),padicValRat.pow,padicValRat.pow] at he
  norm_num at he
  have hv := val2 hp
  rcases lt_trichotomy (padicValRat p k) 0 with h|h|h
  · have hs := padicValRat.add_eq_of_lt hk1 hk one_ne_zero (p:=p)
    rw [padicValRat.one] at hs
    rw [hs h] at he
    exact ⟨padicValRat p a-padicValRat p k,by omega⟩
  · by_cases h1' : padicValRat p (k+1)=0
    · exact ⟨padicValRat p a,by omega⟩
    have hk2 : k+2 ≠ 0 := by
      intro e
      rw [show k+1=(-1:ℚ) by linarith,padicValRat.neg,padicValRat.one] at h1'
      contradiction
    have hn2 : (k+1)+1 ≠ 0 := by rwa [show k+1+1=k+2 by ring]
    have hs := padicValRat.add_eq_min hn2 hk1 one_ne_zero (p:=p)
    rw [padicValRat.one] at hs
    have hn1 := padicValRat.min_le_padicValRat_add hk1 (p:=p)
    rw [h,padicValRat.one,min_self] at hn1
    have he2 := val_mod (p:=p) hn hk hk2 h2
    rw [show k+2=(k+1)+1 by ring, hs h1', min_eq_right hn1] at he2
    exact ⟨padicValRat p b,by omega⟩
  · have hk2 : k+2 ≠ 0 := by
      intro e
      rw [show k=(-2:ℚ) by linarith,padicValRat.neg,hv] at h
      omega
    have hs := padicValRat.add_eq_of_lt (show 1+k ≠ 0 by rwa [add_comm])
      one_ne_zero hk (p:=p)
    have ht := padicValRat.add_eq_of_lt (show 2+k ≠ 0 by rwa [add_comm])
      (by norm_num) hk (p:=p)
    rw [padicValRat.one,add_comm 1 k] at hs
    rw [hv,add_comm 2 k] at ht
    have he2 := val_mod (p:=p) hn hk hk2 h2
    rw [hs h] at he
    rw [ht h] at he2
    exact ⟨2*padicValRat p b-padicValRat p a,by omega⟩

theorem smooth {n e a : ℚ} (hp : p ≠ 2) (hn : n ≠ 0)
    (hv : ¬ (3:ℤ) ∣ padicValRat p n) (ha : 3*a-e ≠ 0) :
    disc (-4*(3*a-e)) (3*e*(4*a-e)) (-6*a^2*e)
      (-3*a^4+4*a^3*e-4*(3*a-e)*n) ≠ 0 := by
  rw [discriminant]
  apply mul_ne_zero (mul_ne_zero (by norm_num) ha)
  intro h
  obtain ⟨k,hk,he⟩ := cusp_param hn h
  exact hv (odd_prime hp hn (div_ne_zero ha (by norm_num)) hk he)

#print axioms odd_prime
#print axioms smooth

end ThreeCubesResearch.IX.Defect
