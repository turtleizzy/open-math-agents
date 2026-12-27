import Dec27TransferLift

/-! Combining the two coordinates and cancelling the ramified factor. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M p : ℕ} {b c d m : ℤ} {A B : Eis}

theorem mix_int (P : ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) :
    ∃ x : ℤ, ∀ p : ℕ, p.Prime → p≤P → x ≡ a p [ZMOD (p:ℤ)^k p] := by
  obtain ⟨t,v,_,_,h⟩ := CRSplit.patch P
    (fun p x => x ≡ a p [ZMOD (p:ℤ)^k p]) (fun p _ _ => ⟨a p,k p,fun _ e => e⟩)
  exact ⟨t+v*0,h 0⟩

def digits (p : ℕ) : ℤ := if p=3 then 27 else p
def extra (p : ℕ) : ℤ := if p=3 then 81 else p

theorem lower (p : ℕ) : digits p ∣ extra p := by
  unfold digits extra
  split <;> simp

theorem mix (P : ℕ) (A : ℕ → Eis) :
    ∃ C : Eis, ∀ p : ℕ, p.Prime → p≤P → Rel (extra p) C (A p) := by
  let k (p : ℕ) := if p=3 then 4 else 1
  obtain ⟨x,hx⟩ := mix_int P (fun p => (A p).re) k
  obtain ⟨y,hy⟩ := mix_int P (fun p => (A p).im) k
  refine ⟨⟨x,y⟩,?_⟩
  intro p hp hl
  rw [show extra p=(p:ℤ)^(k p) by
    by_cases h : p=3
    · subst p; decide
    · simp [extra,k,h]]
  exact ⟨hx p hp hl,hy p hp hl⟩

theorem cancel_mod (h : IsCoprime m b) (e : b*c ≡ b*d [ZMOD m]) :
    c ≡ d [ZMOD m] := by
  rw [Int.modEq_iff_dvd,←mul_sub] at e
  exact Int.modEq_iff_dvd.mpr (h.dvd_of_dvd_mul_left e)

theorem Rel.cancel (h : IsCoprime m b) (e : Rel m ((b:Eis)*A) ((b:Eis)*B)) :
    Rel m A B :=
  ⟨cancel_mod h (by simpa using e.1),cancel_mod h (by simpa using e.2)⟩

theorem Rel.div_three (hp : p.Prime) (e : Rel (extra p) ((3:Eis)*A) (3*B)) :
    Rel (digits p) A B := by
  by_cases h : p=3
  · subst p
    have hr : 3*A.re ≡ 3*B.re [ZMOD 3*27] := by simpa [extra] using e.1
    have hi : 3*A.im ≡ 3*B.im [ZMOD 3*27] := by simpa [extra] using e.2
    exact ⟨Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0) hr,
      Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0) hi⟩
  have cp : IsCoprime (p:ℤ) 3 := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
  simp only [digits,extra,if_neg h] at *
  exact Rel.cancel cp (by simpa using e)

theorem full_precision (r : Range b P M)
    (h : ∀ p : ℕ, p.Prime → p≤P → c ≡ d [ZMOD (p:ℤ)^M]) :
    c ≡ d [ZMOD M] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases hk : k=0
  · simp [hk]
  have dp : p∣M := (dvd_pow_self p hk).trans hpk
  have le := (r.primes hp).mp (by exact_mod_cast dp)
  have lt : k≤M := (Nat.lt_two_pow_self (n:=k)).le.trans
    ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd r.pos hpk))
  have hh := Int.modEq_iff_dvd.mp ((h p hp le).of_dvd (pow_dvd_pow (p:ℤ) lt))
  simpa using Int.natAbs_dvd_natAbs.mpr hh

#print axioms full_precision
#print axioms Rel.div_three

end ThreeCubesResearch.ResidualTransfer
