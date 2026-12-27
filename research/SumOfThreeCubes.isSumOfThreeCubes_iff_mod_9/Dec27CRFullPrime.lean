import Dec27CRFullInput

/-! The auxiliary Dirichlet progression for a prescribed rational seed. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h : ℤ} {d : ℕ}

def modulus (b : ℤ) (d : ℕ) : ℤ := (9*7)*b*d

theorem Input.cop_b (f : Input b d h) : IsCoprime h b := by
  apply coprime_of_prime
  intro p pp ph pb
  by_cases hl : p≤3
  · have := pp.two_le
    interval_cases p
    · have e := f.two
      unfold Int.ModEq at e
      omega
    · have e := f.three
      unfold Int.ModEq at e
      omega
  have e := f.atB p pp (by omega) pb
  have pd : (p:ℤ)∣4 := e.dvd_iff.mp ph
  have p4 : p∣4 := by exact_mod_cast pd
  have := (pp.dvd_mul.mp (show p∣2*2 from p4)).elim id id
  have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp this
  omega

theorem Input.at_three (f : Input b d h) : h^3-b ≡ 1 [ZMOD 3] := by
  have e : h^3 ≡ h [ZMOD ((3:ℕ):ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    push_cast
    exact (by decide : ∀ x : ZMod 3, x^3=x) _
  have q := f.three
  unfold Int.ModEq at e q ⊢
  omega

theorem Input.cop_three (f : Input b d h) : IsCoprime (h^3-b) 3 := by
  obtain ⟨q,hq⟩ := f.at_three.dvd
  exact ⟨1,q,by linear_combination -hq⟩

theorem Input.cop_h (f : Input b d h) : IsCoprime (h^3-b) h := by
  obtain ⟨x,y,e⟩ := f.cop_b
  exact ⟨-y,x+y*h^2,by linear_combination e⟩

theorem Input.cop_level (f : Input b d h) : IsCoprime (h^3-b) b := by
  obtain ⟨x,y,e⟩ := f.cop_b.pow_left (m:=3)
  exact ⟨x,x+y,by linear_combination e⟩

theorem Input.cop_mod (f : Input b d h) : IsCoprime (h^3-b) (modulus b d) := by
  have h7 : IsCoprime (h^3-b) 7 := by
    apply IsCoprime.symm
    have h₇ : ∀ a : ZMod 7, (seven a)^3-a≠0 := by decide +kernel
    have cp : IsCoprime ((7:ℕ):ℤ) (h^3-b) := by
      apply cp_cast (by decide)
      push_cast
      rw [f.at7]
      exact h₇ _
    exact cp
  have h9 : IsCoprime (h^3-b) 9 := by simpa using f.cop_three.pow_right (n:=2)
  exact ((h9.mul_right h7).mul_right f.cop_level).mul_right
    (f.cop_h.of_isCoprime_of_dvd_right f.atD)

theorem Input.cop_other (f : Input b d h) : IsCoprime (h^3-b) (h^3+8*b) := by
  obtain ⟨x,y,e⟩ := (f.cop_three.pow_right (n:=2)).mul_right f.cop_level
  exact ⟨x-y,y,by linear_combination e⟩

theorem Input.prime (f : Input b d h) :
    ∃ p : ℕ, p.Prime ∧ ∃ u : ℤ, modulus b d∣u ∧ (h^3+8*b)∣u ∧
      0<u ∧ u<p ∧ h<p ∧ 3<p ∧ (p:ℤ)=h^3+3*h^2*u-b := by
  have hp := f.pos
  have bn := f.plan.nz
  have dp := f.plan.pos
  have n0 : h^3+8*b≠0 := by
    have e := f.at_three
    unfold Int.ModEq at e
    omega
  let w := modulus b d*(h^3+8*b)
  let q := 3*h^2*w^2
  have nw : w≠0 := mul_ne_zero (by unfold modulus;positivity) n0
  have q0 : 0<q := by unfold q;positivity
  have eq : (q.natAbs:ℤ)=q := by rw [Int.natCast_natAbs,abs_of_pos q0]
  have hc : IsCoprime (h^3-b) (q.natAbs:ℤ) := by
    rw [eq]
    exact (f.cop_three.mul_right f.cop_h.pow_right).mul_right
      (f.cop_mod.mul_right f.cop_other).pow_right
  obtain ⟨p,gt,pp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (h^3+|b|+10).natAbs
    (by omega) hc
  rw [eq] at he
  obtain ⟨a,ha⟩ := he.symm.dvd
  let u := w^2*a
  have hh : (p:ℤ)=h^3+3*h^2*u-b := by unfold u;unfold q at ha;linear_combination ha
  have hn : h^3+|b|+10 < (p:ℤ) := by omega
  have hu : 0<u := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) bad,neg_le_abs b]
  have h3 : h≤h^3 := by
    nlinarith [mul_nonneg (show 0≤h-1 by omega) (show 0≤h*(h+1) by positivity)]
  have hab := abs_nonneg b
  have dw : w∣u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  refine ⟨p,pp,u,dvd_trans (dvd_mul_right _ _) dw,dvd_trans (dvd_mul_left _ _) dw,
    hu,?_,by omega,by omega,hh⟩
  have hi : 1≤h^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hu.le,le_abs_self b]

#print axioms Input.prime

end ThreeCubesResearch.CRSplit.Full
