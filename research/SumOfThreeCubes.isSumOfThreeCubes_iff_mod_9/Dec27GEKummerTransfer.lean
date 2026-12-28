import Dec27GEKummer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! A normalized square multiplication on a row with supported local lifts
is equivalent to the original discriminant being square. -/
namespace ThreeCubesResearch.GEKummer

variable {m p s : ℤ}

private theorem square_of_even (hm : 0<m)
    (h : ∀ (q : ℕ) [Fact q.Prime], padicValInt q m % 2 = 0) :
    IsSquare m := by
  let u := m.natAbs
  have nz : u ≠ 0 := Int.natAbs_ne_zero.mpr hm.ne'
  let r := ∏ q ∈ u.primeFactors, q^(u.factorization q / 2)
  have hr : r^2 = u := by
    calc
      r^2 = ∏ q ∈ u.primeFactors, (q^(u.factorization q/2))^2 := by
        rw [← Finset.prod_pow]
      _ = ∏ q ∈ u.primeFactors, q^(u.factorization q) := by
        apply Finset.prod_congr rfl
        intro q hq
        have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        have e : padicValNat q u % 2 = 0 := h q
        rw [← pow_mul, Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hq)]
        congr 1
        omega
      _ = u := (Nat.prod_primeFactors_pow_factorization nz).symm
  refine ⟨(r : ℤ), ?_⟩
  rw [← sq, ← Nat.cast_pow, hr, Int.natCast_natAbs, abs_of_pos hm]

private theorem even_of_square {q : ℕ} [Fact q.Prime]
    (h : IsSquare (m : ℤ_[q])) : padicValInt q m % 2 = 0 := by
  obtain ⟨r, hr⟩ := h
  have he : (padicValInt q m : ℤ) = ((r^2 : ℤ_[q]).valuation : ℤ) := by
    rw [sq, ← hr, ← PadicInt.valuation_coe, PadicInt.coe_intCast, Padic.valuation_intCast]
  rw [PadicInt.valuation_pow] at he
  omega

private theorem unit_val {q : ℕ} {u : ℤ} (h : ¬ (q:ℤ) ∣ u) :
    padicValRat q u = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero]

def Transfer (m p s : ℤ) : Prop :=
  ∃ a b c : ℚ, let D : ℚ := 8*(s:ℚ)^3 + 6*p*m
               2*a*b+D*c^2=2*s*(b^2+2*a*c) ∧
               a^2+2*D*b*c-2*s*(2*a*b+D*c^2)=m

theorem transfer_iff (hm : 0<m) (np : p≠0) (ns : s≠0)
    (localSq : ∀ (q : ℕ) [Fact q.Prime], (q : ℤ) ∣ 6*p*s → IsSquare (m : ℤ_[q])) :
    Transfer m p s ↔ IsSquare m := by
  constructor
  · rintro ⟨a,b,c,hz,hl⟩
    apply square_of_even hm
    intro q _
    by_cases dv : (q:ℤ) ∣ 6*p*s
    · exact even_of_square (localSq q dv)
    have nq : ¬ (q:ℤ) ∣ 6 := fun h => dv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have n₃ : ¬ (q:ℤ) ∣ 3 := fun h => nq (dvd_trans h (by decide))
    have n₂ : ¬ (q:ℤ) ∣ 2 := fun h => nq (dvd_trans h (by decide))
    have v₃ : padicValRat q 3 = 0 := by simpa using unit_val n₃
    have v₂ : padicValRat q 2 = 0 := by simpa using unit_val n₂
    have v₆ : padicValRat q 6 = 0 := by simpa using unit_val nq
    have v₄ : padicValRat q 4 = 0 := by
      rw [show (4:ℚ)=2^2 by norm_num, padicValRat.pow, v₂, mul_zero]
    have vp : padicValRat q p = 0 :=
      unit_val (fun h => dv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    have vs : padicValRat q s = 0 := unit_val (fun h => dv (dvd_mul_of_dvd_right h _))
    have vm : 0 ≤ padicValRat q m := by rw [padicValRat.of_int]; omega
    have e := even_valuation rfl hz hl v₃ v₄ v₆ vm vp vs
        (Int.cast_ne_zero.mpr hm.ne') (Int.cast_ne_zero.mpr np) (Int.cast_ne_zero.mpr ns)
    rw [padicValRat.of_int] at e
    omega
  · rintro ⟨r, hr⟩
    refine ⟨r,0,0,?_⟩
    simp [hr, sq]

#print axioms transfer_iff

end ThreeCubesResearch.GEKummer
