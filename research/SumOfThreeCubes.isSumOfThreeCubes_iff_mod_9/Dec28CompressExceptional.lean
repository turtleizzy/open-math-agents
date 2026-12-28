import Dec28CompressRay

/-! Lifts at the primes of the level, including the two ramified cases. -/
namespace ThreeCubesResearch.Compress

variable {n : ℤ} {p : ℕ}

theorem L_two (x : ℤ) : L (4*x-1) 1 1 = 4*base 2 3 (-6) 8 x := by
  unfold L v base part
  ring

theorem L_three (x : ℤ) : L (3*x-1) 1 1 = 9*base 3 1 (-1) 1 x := by
  unfold L v base part
  ring

theorem L_p (q x : ℤ) : L (q*x-1) 1 1 = q*base q 3 (-3) q x := by
  unfold L v base part
  ring

theorem at_two (h : 4∣n) (k : ℕ) :
    ∃ a : ℤ, scaled a 1 1 ≡ 108*n [ZMOD (2:ℤ)^k] ∧ ¬2∣a ∧ 4∣L a 1 1 := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨x,hx⟩ := onto_step (p:=2) (u:=27) (c:=3)
    (by norm_num [Int.isCoprime_iff_nat_coprime]) (-6) 8 4 4 2 (27*y) k
  refine ⟨4*x-1,?_,by omega,⟨_,L_two x⟩⟩
  have e : scaled (4*x-1) 1 1=16*step 2 3 (-6) 8 4 4 27 2 x := by
    unfold scaled A step side
    rw [L_two]
    ring
  rw [e,show (108:ℤ)*(4*y)=16*(27*y) by ring]
  exact hx.mul_left 16

theorem at_three (h : 9∣n) (k : ℕ) :
    ∃ a : ℤ, scaled a 1 1 ≡ 108*n [ZMOD (3:ℤ)^k] ∧ ¬3∣a := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨x,hx⟩ := onto_step (p:=3) (u:=4) (c:=1)
    (by norm_num [Int.isCoprime_iff_nat_coprime]) (-1) 1 3 9 1 (4*y) k
  refine ⟨3*x-1,?_,by omega⟩
  have e : scaled (3*x-1) 1 1=243*step 3 1 (-1) 1 3 9 4 1 x := by
    unfold scaled A step side
    rw [L_three]
    ring
  rw [e,show (108:ℤ)*(9*y)=243*(4*y) by ring]
  exact hx.mul_left 243

theorem at_prime (hp : p.Prime) (h2 : p≠2) (h3 : p≠3) (h : (p:ℤ)∣n) (k : ℕ) :
    ∃ a : ℤ, scaled a 1 1 ≡ 108*n [ZMOD (p:ℤ)^k] ∧ ¬(p:ℤ)∣a := by
  obtain ⟨y,rfl⟩ := h
  have hq := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (p:ℤ) (108*3) := by
    have r (q : ℕ) (hq : q.Prime) (e : p≠q) : IsCoprime (p:ℤ) q :=
      (hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp e)).isCoprime
    rw [show (108:ℤ)*3=(2:ℤ)^2*3^4 by decide]
    have v : IsCoprime (p:ℤ) 2 := r 2 Nat.prime_two h2
    have w : IsCoprime (p:ℤ) 3 := r 3 Nat.prime_three h3
    exact v.pow_right.mul_right w.pow_right
  obtain ⟨x,hx⟩ := onto_step (u:=108) (c:=3) hc (-3) p p p p (108*y) k
  refine ⟨p*x-1,?_,?_⟩
  · have e : scaled (p*x-1) 1 1=p*step p 3 (-3) p p p 108 p x := by
      unfold scaled A step side
      rw [L_p]
      ring
    rw [e,show (108:ℤ)*(p*y)=p*(108*y) by ring]
    exact hx.mul_left _
  intro d
  have u : (p:ℤ)∣1 := by simpa using dvd_sub (dvd_mul_right (p:ℤ) x) d
  exact hq.not_isUnit (isUnit_of_dvd_one u)

#print axioms at_two
#print axioms at_three
#print axioms at_prime

end ThreeCubesResearch.Compress
