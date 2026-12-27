import Mathlib

/-! A bounded binary cubic after the real part changes sign. -/
namespace ThreeCubesResearch.IDWeight

private theorem primitive {P Q d k U : ℤ} (hc : IsCoprime P Q)
    (hd : d∣P^3) (e : d=P*U-k*Q) : d∣k^3 := by
  have h : IsCoprime d (Q^3) := (hc.pow_left.pow_right).of_isCoprime_of_dvd_left hd
  apply h.dvd_of_dvd_mul_right
  rw [←mul_pow]
  have h1 : k*Q ≡ P*U [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨1,by linarith⟩
  apply (h1.pow 3).dvd_iff.mpr
  rw [mul_pow]
  exact dvd_mul_of_dvd_left hd _

private def posneg (p : ℕ) (i : Fin 4) (s : Bool) : ℤ :=
  if s then ↑(p^i.val) else -↑(p^i.val)

private theorem prime_power {p : ℕ} {d : ℤ} (hp : Nat.Prime p) (h : d∣(p:ℤ)^3) :
    ∃ (i : Fin 4) (s : Bool), d=posneg p i s := by
  have hd : d.natAbs ∣ p^3 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨⟨i,by omega⟩,?_⟩
  rcases Int.natAbs_eq_iff.mp he with he|he
  · exact ⟨true,he⟩
  · exact ⟨false,he⟩

private theorem options : ∀ (i j : Fin 4) (r s : Bool),
    let L := posneg 5 i r
    let R := posneg 17 j s
    IsSquare (93*L^2+132*R) →
    ((L=1 ∨ L= -1) ∧ R=1) ∨ ((L=5 ∨ L= -5) ∧ R= -17) ∨
      ((L=125 ∨ L= -125) ∧ R= -4913) := by
  intro i j r s
  fin_cases i <;> fin_cases j <;> cases r <;> cases s <;> norm_num [posneg]

private theorem discriminate {L R Q : ℤ} (hQ : Q≠0)
    (hl : L∣5^3) (hr : R∣17^3) (e : R=L^2+15*L*Q+33*Q^2) :
    L+5*Q=0 ∨ 85*Q-42*(L+5*Q)=0 := by
  have hs : (66*Q+15*L)^2=93*L^2+132*R := by linear_combination -132*e
  have hq : IsSquare (93*L^2+132*R) := hs ▸ IsSquare.sq _
  obtain ⟨i,r,hi⟩ := prime_power (by decide : Nat.Prime 5) (by simpa using hl : L∣(↑(5:ℕ):ℤ)^3)
  obtain ⟨j,s,hj⟩ := prime_power (by decide : Nat.Prime 17) (by simpa using hr : R∣(↑(17:ℕ):ℤ)^3)
  have ht : ((L=1 ∨ L= -1) ∧ R=1) ∨ ((L=5 ∨ L= -5) ∧ R= -17) ∨
      ((L=125 ∨ L= -125) ∧ R= -4913) := by
    rw [hi,hj] at hq ⊢
    exact options i j r s hq
  rcases ht with ⟨hL,rfl⟩|⟨hL,rfl⟩|⟨hL,rfl⟩
  · have hx : (66*Q+15*L)^2=15^2 := by rcases hL with rfl|rfl <;> linear_combination hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h <;> omega
  · have hx : (66*Q+15*L)^2=9^2 := by rcases hL with rfl|rfl <;> linear_combination hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h <;> omega
  · have hx : (66*Q+15*L)^2=897^2 := by rcases hL with rfl|rfl <;> linear_combination hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h <;> omega

theorem primitive_cubic {a P Q : ℤ} (ha : a≠0) (hc : IsCoprime P Q) (hQ : Q≠0)
    (h : a^3*(P^3-42*P*Q^2+85*Q^3)=85*Q^3-42*P*Q^2) : P=0 := by
  let L := P-5*Q
  let R := P^2+5*P*Q-17*Q^2
  have hd : L*R∣P^3 := by
    refine ⟨1-a^3,?_⟩
    dsimp [L,R]
    linear_combination h
  have hl : L∣5^3 := primitive (U:=1) hc ((dvd_mul_right L R).trans hd) (by dsimp [L]; ring)
  have hr : R∣17^3 := primitive (Q:=Q^2) (U:=P+5*Q) hc.pow_right ((dvd_mul_left R L).trans hd)
    (by dsimp [R]; ring)
  rcases discriminate hQ hl hr (by dsimp [R,L];ring) with h'|h'
  · dsimp [L] at h'
    omega
  dsimp [L] at h'
  apply (show Odd 3 by decide).pow_injective
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  linear_combination h+(1-a^3)*Q^2*h'

#print axioms primitive_cubic

end ThreeCubesResearch.IDWeight
