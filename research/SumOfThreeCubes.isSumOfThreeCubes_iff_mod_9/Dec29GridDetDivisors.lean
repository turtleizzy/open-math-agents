import Mathlib

/-! The two integral discriminants for the norm from the quadratic field of discriminant minus eight. -/
namespace ThreeCubesResearch.GridDet

private def signed (u : ℕ) (s : Bool) : ℤ :=
  if s then (2:ℤ)^u else - (2:ℤ)^u

private theorem lift {d : ℤ} {k : ℕ} (h : d ∣ 2^k) :
    ∃ (i : Fin (k+1)) (s : Bool), d=signed i s := by
  have hd : d.natAbs ∣ 2^k := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  refine ⟨⟨i,by omega⟩,?_⟩
  rcases Int.natAbs_eq_iff.mp he with he|he
  · exact ⟨true,by simpa [signed] using he⟩
  · exact ⟨false,by simpa [signed] using he⟩

private theorem positive : ∀ (i : Fin 4) (s : Bool),
    let d := signed i s
    IsSquare (60*(8/d)+96*d^2) → d=1 ∨ d= -2 ∨ d= -8 := by
  intro i s
  fin_cases i <;> cases s <;> norm_num [signed]

theorem pos {a d : ℤ} (ha : a≠0) (h : d*(15*a^2-6*a*d-d^2)=8) : a=1 := by
  have hd : d≠0 := by intro e; norm_num [e] at h
  have hs : IsSquare (60*(8/d)+96*d^2) := by
    rw [Int.ediv_eq_of_eq_mul_right hd h.symm,
        show 60*(15*a^2-6*a*d-d^2)+96*d^2=(30*a-6*d)^2 by ring]
    exact IsSquare.sq _
  obtain ⟨i,s,hi⟩ := lift (d:=d) (k:=3) ⟨_,h.symm⟩
  have hl : d=1 ∨ d= -2 ∨ d= -8 := by
    rw [hi] at hs ⊢
    exact positive i s hs
  rcases hl with rfl|rfl|rfl
  · have he : (a-1)*(15*a+9)=0 := by linear_combination h
    rcases mul_eq_zero.mp he with he|he <;> omega
  · have he : a*(30*a+24)=0 := by linear_combination -h
    rcases mul_eq_zero.mp he with he|he <;> omega
  have he : (a-1)*(120*a+504)=0 := by linear_combination -h
  rcases mul_eq_zero.mp he with he|he <;> omega

private theorem negative : ∀ (i : Fin 5) (j : Fin 2) (s t : Bool),
    let u := signed i s
    let v := signed j t
    IsSquare (15*v+6*u^2) →
    ((u=1 ∨ u= -1) ∧ v=2) ∨ ((u=2 ∨ u= -2) ∧ v= -1) ∨
    ((u=4 ∨ u= -4) ∧ v= -1) ∨ ((u=16 ∨ u= -16) ∧ v= -1) := by
  intro i j s t
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;> norm_num [signed]

theorem neg {u v Q : ℤ} (hq : Q≠0) (hu : u∣16) (hv : v∣2)
    (h : v=2*u^2+12*u*Q+15*Q^2) :
    u+2*Q=0 ∨ u+4*Q=0 ∨ 9*u+16*Q=0 := by
  have he : (15*Q+6*u)^2=15*v+6*u^2 := by linear_combination -15*h
  have hs : IsSquare (15*v+6*u^2) := he ▸ IsSquare.sq _
  obtain ⟨i,s,hi⟩ := lift (d:=u) (k:=4) hu
  obtain ⟨j,t,hj⟩ := lift (d:=v) (k:=1) hv
  have hl : ((u=1 ∨ u= -1) ∧ v=2) ∨ ((u=2 ∨ u= -2) ∧ v= -1) ∨
      ((u=4 ∨ u= -4) ∧ v= -1) ∨ ((u=16 ∨ u= -16) ∧ v= -1) := by
    rw [hi,hj] at hs ⊢
    exact negative i j s t hs
  rcases hl with ⟨h1,rfl⟩|⟨h1,rfl⟩|⟨h1,rfl⟩|⟨h1,rfl⟩
  · have h2 : (15*Q+6*u)^2=6^2 := by rcases h1 with rfl|rfl <;> linear_combination he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with k|k <;> omega
  · have h2 : (15*Q+6*u)^2=3^2 := by rcases h1 with rfl|rfl <;> linear_combination he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with k|k <;> omega
  · have h2 : (15*Q+6*u)^2=9^2 := by rcases h1 with rfl|rfl <;> linear_combination he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with k|k <;> omega
  have h2 : (15*Q+6*u)^2=39^2 := by rcases h1 with rfl|rfl <;> linear_combination he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with k|k <;> omega

#print axioms pos
#print axioms neg

end ThreeCubesResearch.GridDet
