import Dec29DyadicCountCriterion
import Dec28XSTriUniform

/-! Every prescribed finite collection of prime tests can be met by a single row at every admissible level. -/
namespace ThreeCubesResearch.DyadicCount

open Stride XS

theorem avoid {n : ℤ} (nz : n≠0) (ok : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (m : ℕ) (v : 0< m) :
    ∃ (T : ℕ → Vec) (d : ℕ), Row n T ∧ Uniform T ∧ 1< d ∧ d.Coprime m ∧ d.Coprime 2 ∧
      ∀ p : ℕ, p.Prime → Odd p → (Many T p ↔ ¬p∣d) := by
  obtain ⟨D,A,C,T,g,c,f⟩ := QuadLift.universal nz ok m v
  exact ⟨T,D.natAbs,⟨f.compatible,f.accurate⟩,bound f g,g.big,
    by simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp c,
    by simpa using Int.isCoprime_iff_nat_coprime.mp g.two,
    fun _ hp o => exact_primes f g hp o⟩

theorem finite_primes (n : ℤ) :
    (¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ m : ℕ, 0< m → ∃ T : ℕ → Vec, Row n T ∧ Uniform T ∧
      ∀ p : ℕ, p.Prime → Odd p → p∣m → Many T p := by
  constructor
  · intro ok m u
    by_cases z : n=0
    · obtain ⟨f,d,h⟩ := constant (n:=n) 0 (by simp [cube,z])
      exact ⟨_,f,d,fun p hp o _ => h p hp o⟩
    obtain ⟨T,d,f,h,_,c,_,a⟩ := avoid z ok m u
    exact ⟨T,f,h,fun p hp o w => (a p hp o).mpr
      (hp.coprime_iff_not_dvd.mp (c.symm.of_dvd_left w))⟩
  intro h
  obtain ⟨T,r,_⟩ := h 1 Nat.one_pos
  exact Tri.admissible_of_level (x:=T 3 0) (y:=T 3 1) (z:=T 3 2)
    (by simpa only [Nat.cast_ofNat,show (3:ℤ)^2=9 by decide,cube] using r.precise 3 (by decide))

#print axioms avoid
#print axioms finite_primes
#print axioms all_primes
#print axioms criterion

end ThreeCubesResearch.DyadicCount
