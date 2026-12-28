import Dec28SpinClean
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Choosing a signed prime or twice a signed prime in the determinant class. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {a b : ℤ} {m : ℕ}

theorem inert_progression (hm : 0 < m) (hc : IsCoprime a (3*(m:ℤ))) (P : ℕ) :
    ∃ (q : ℕ) (s : ℤ), P<q ∧ q.Prime ∧ q%3=2 ∧ (s=1 ∨ s= -1) ∧
      s*q ≡ a [ZMOD 3*m] := by
  have h3 : ¬3 ∣ a := by
    intro h
    exact Int.prime_three.not_isUnit (hc.isUnit_of_dvd' h (dvd_mul_right 3 _))
  have hh : a%3=2 ∨ (-a)%3=2 := by omega
  have go (t : ℤ) (hu : IsCoprime t (3*(m:ℤ))) (ht : t%3=2) :
      ∃ q : ℕ, P<q ∧ q.Prime ∧ q%3=2 ∧ (q:ℤ) ≡ t [ZMOD 3*m] := by
    obtain ⟨q,hl,hq,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq P (q:=3*m)
      (a:=t) (by omega) (by simpa using hu)
    have e : (q:ℤ) ≡ t [ZMOD 3*m] := by simpa using he
    have e3 := (e.of_dvd (dvd_mul_right (3:ℤ) _)).eq
    exact ⟨q,hl,hq,by omega,e⟩
  rcases hh with h|h
  · obtain ⟨q,hl,hq,h2,he⟩ := go a hc h
    exact ⟨q,1,hl,hq,h2,Or.inl rfl,by simpa using he⟩
  · obtain ⟨q,hl,hq,h2,he⟩ := go (-a) hc.neg_left h
    exact ⟨q,-1,hl,hq,h2,Or.inr rfl,by simpa using he.neg⟩

theorem choose_prime (hm : 0 < m) (hab : a*b ≡ 2 [ZMOD 6*m]) (P : ℕ) :
    ∃ (q : ℕ) (k : ℤ), P<q ∧ q.Prime ∧ q%3=2 ∧ (q:ℤ) ∣ k ∧ k ∣ 2*q ∧
      k ≡ a [ZMOD 6*m] := by
  obtain ⟨t,ht⟩ := hab.dvd
  by_cases he : 2 ∣ a
  · obtain ⟨r,hr⟩ := he
    rw [hr] at ht
    have hc : IsCoprime r (3*(m:ℤ)) := ⟨b,t,by
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      linear_combination -ht⟩
    obtain ⟨q,s,hl,hq,h2,hs,e⟩ := inert_progression hm hc P
    refine ⟨q,2*(s*q),hl,hq,h2,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,?_,?_⟩
    · rcases hs with rfl|rfl <;> simp
    · rw [hr,show 6*(m:ℤ)=2*(3*m) by ring]
      exact e.mul_left'
  · let r := a/2
    have hr : a=2*r+1 := by unfold r; omega
    have hc : IsCoprime a (3*((2*m:ℕ):ℤ)) := by
      push_cast
      exact ⟨1-r*b,-r*t,by linear_combination hr + r*ht⟩
    obtain ⟨q,s,hl,hq,h2,hs,e⟩ := inert_progression (m:=2*m) (by omega) hc P
    refine ⟨q,s*q,hl,hq,h2,dvd_mul_left _ _,?_,?_⟩
    · rcases hs with rfl|rfl <;> simp
    · push_cast at e
      rwa [show 6*(m:ℤ)=3*(2*m) by ring]

end ThreeCubesResearch.Spin
