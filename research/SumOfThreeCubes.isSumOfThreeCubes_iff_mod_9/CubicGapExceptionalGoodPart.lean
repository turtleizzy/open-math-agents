import CubicGapExceptionalPrimitiveNorm
import Mathlib.Data.Nat.Factorization.Basic

/-! A fixed p-adic lower bound at finitely many primes leaves a uniform
fraction of every nonzero level supported on the remaining primes. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalGoodPart
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem dvd_norm (p : Nat.Primes) {m n : ℕ} (h : m∣n) : ‖(n:ℚ_[p.1])‖≤‖(m:ℚ_[p.1])‖ := by
  obtain ⟨t,rfl⟩ := h
  rw [Nat.cast_mul,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact_mod_cast Padic.norm_int_le_one (p:=p.1) (t:ℤ)

theorem exponent (p : Nat.Primes) (η : ℝ) (ep : 0<η) :
    ∃ C : ℕ, 0<C ∧ ∀ m : ℕ, η≤‖(m:ℚ_[p.1])‖ → p.1^(m.factorization p.1)≤C := by
  have pl : ‖(p.1:ℚ_[p.1])‖<1 := Padic.norm_natCast_lt_one_iff.mpr (dvd_refl _)
  obtain ⟨e,cut⟩ := exists_pow_lt_of_lt_one ep pl
  refine ⟨p.1^e,pow_pos p.2.pos _,?_⟩
  intro m low
  apply Nat.pow_le_pow_right p.2.pos
  by_contra! bad
  have pow := pow_le_pow_of_le_one (norm_nonneg (p.1:ℚ_[p.1])) pl.le bad.le
  have ub := dvd_norm p (Nat.ordProj_dvd m p.1)
  change ‖(m:ℚ_[p.1])‖≤‖((p.1^(m.factorization p.1):ℕ):ℚ_[p.1])‖ at ub
  rw [Nat.cast_pow,norm_pow] at ub
  exact (not_le_of_gt cut) (low.trans (ub.trans pow))

theorem extract (S : Finset Nat.Primes) (η : Nat.Primes→ℝ) (ep : ∀ p, 0<η p) :
    ∃ B : ℕ, 0<B ∧ ∀ n : ℕ, n≠0 → (∀ p∈S, η p≤‖(n:ℚ_[p.1])‖) →
      ∃ b g : ℕ, n=b*g ∧ b≤B ∧ (∀ p∈S, ¬p.1∣g) ∧ (∀ p : Nat.Primes, p.1∣b → p∈S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,by decide,fun n _ _ => ⟨1,n,by simp,le_rfl,by simp,fun p h => False.elim (p.2.not_dvd_one h)⟩⟩
  | @insert q S nq ih =>
    obtain ⟨B,bp,prior⟩ := ih
    obtain ⟨C,cp,expo⟩ := exponent q (η q) (ep q)
    refine ⟨C*B,Nat.mul_pos cp bp,?_⟩
    intro n nn vals
    let P := q.1^n.factorization q.1
    let Q := n/P
    have product : P*Q=n := Nat.ordProj_mul_ordCompl_eq_self ..
    have qn : Q≠0 := fun z => nn (by rw [←product,z,mul_zero])
    have dq : Q∣n := ⟨P,by rw [←product,mul_comm]⟩
    obtain ⟨b,g,bg,bb,aff,sup⟩ := prior Q qn (fun p h => (vals p (Finset.mem_insert_of_mem h)).trans (dvd_norm p dq))
    refine ⟨P*b,g,?_,Nat.mul_le_mul (expo n (vals q (Finset.mem_insert_self ..))) bb,?_,?_⟩
    · rw [←product,bg,Nat.mul_assoc]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact fun h => (Nat.not_dvd_ordCompl p.2 nn) (show p.1∣Q from h.trans (bg ▸ dvd_mul_left g b))
      · exact aff p hp
    · intro p h
      rcases p.2.dvd_mul.mp h with hp|hb
      · have eq : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (p.2.dvd_of_dvd_pow hp))
        exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert_of_mem (sup p hb)

#print axioms exponent
#print axioms extract
end ThreeCubesResearch.CubicGapExceptionalGoodPart
