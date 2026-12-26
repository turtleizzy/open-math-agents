import Dec26LocalPatch
import Mathlib.Data.Nat.ChineseRemainder

/-! Combine a chosen local condition with arbitrarily deep tests at
all primes. No search bound is imposed on the testing modulus. -/
namespace ThreeCubesResearch.CubicPatch

variable {n : ℤ} {M : ℕ} {p : ℕ}

lemma combine (M : ℕ) (a : ℕ → ℤ) :
    ∃ x : ℤ, ∀ q ∈ M.primeFactors, x≡a q [ZMOD (q:ℤ)^(M.factorization q+2)] := by
  let s : ℕ → ℕ := fun q => q^(M.factorization q+2)
  have ns (q : ℕ) (h : q∈M.primeFactors) : s q≠0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero
  have cp : Set.Pairwise (M.primeFactors:Set ℕ) (fun i j => (s i).Coprime (s j)) :=
    fun _ hi _ hj ne => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj) ne
  let v (q : ℕ) := (a q:ZMod (s q)).val
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset v s M.primeFactors ns cp
  refine ⟨x,?_⟩
  intro q hq
  let : NeZero (s q) := ⟨ns q hq⟩
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  change (x:ZMod (s q))=_
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr (hx q hq)]
  simp [v]

lemma reassemble (hm : M≠0) {x : ℤ} (h : ∀ q∈M.primeFactors,
    x≡n [ZMOD (q:ℤ)^(M.factorization q+2)]) : x≡n [ZMOD (M:ℤ)] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k pr dv
  by_cases hk : k=0
  · simp [hk]
  have hq := Nat.mem_primeFactors.mpr ⟨pr,dvd_trans (dvd_pow (dvd_refl _) hk) dv,hm⟩
  have le := (pr.pow_dvd_iff_le_factorization hm).mp dv
  rw [←Int.natCast_dvd,Int.natCast_pow]
  exact dvd_trans (pow_dvd_pow _ (by omega)) (h q hq).dvd

theorem combined_row (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (p : ℕ)
    (hm : M≠0) (cover : 3*n.natAbs∣M) :
    ∃ x y z : ℤ, Patch n p x y ∧ x^3+y^3+z^3 ≡ n [ZMOD (M:ℤ)] := by
  have e (q : ℕ) : ∃ a b c : ℤ, q∈M.primeFactors →
      Row n p q a b ∧ a^3+b^3+c^3 ≡ n [ZMOD (q:ℤ)^(M.factorization q+2)] := by
    by_cases h : q∈M.primeFactors
    · obtain ⟨a,b,c,he⟩ := local_row hn (Nat.prime_of_mem_primeFactors h) p (M.factorization q+2)
      exact ⟨a,b,c,fun _ => he⟩
    · exact ⟨0,0,0,fun ha => (h ha).elim⟩
  choose a b c he using e
  obtain ⟨x,hx⟩ := combine M a
  obtain ⟨y,hy⟩ := combine M b
  obtain ⟨z,hz⟩ := combine M c
  refine ⟨x,y,z,⟨?_,?_⟩,?_⟩
  · have h3 : 3∈M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three,dvd_trans (dvd_mul_right _ _) cover,hm⟩
    have hr : AtThree n p (a 3) (b 3) := by simpa [Row] using (he 3 h3).1
    have d : (9:ℤ)∣((3:ℕ):ℤ)^(M.factorization 3+2) := pow_dvd_pow (3:ℤ) (by omega : 2≤_)
    exact hr.move ((hx _ h3).of_dvd d) ((hy _ h3).of_dvd d)
  · intro q hq ne
    obtain ⟨hq',dv,_⟩ := Nat.mem_primeFactors.mp hq
    have mem : q∈M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq',dvd_trans (dvd_mul_of_dvd_right dv _) cover,hm⟩
    have d : (q:ℤ)∣(q:ℤ)^(M.factorization q+2) := dvd_pow (dvd_refl _) (by omega)
    rw [(ZMod.intCast_eq_intCast_iff ..).mpr ((hx _ mem).of_dvd d),
      (ZMod.intCast_eq_intCast_iff ..).mpr ((hy _ mem).of_dvd d)]
    exact (if_neg ne).mp (he q mem).1 hq
  · apply reassemble hm
    intro q hq
    exact ((((hx q hq).pow 3).add ((hy q hq).pow 3)).add ((hz q hq).pow 3)).trans (he q hq).2

#print axioms combined_row
end ThreeCubesResearch.CubicPatch
