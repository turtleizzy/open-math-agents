import Dec30NXSolidStrip

/-! From cube conditions at primes to a root at an arbitrary signed modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p : ℕ} {m n : ℤ}

def At (p : ℕ) (n : ℤ) : Prop := ∃ x : ZMod p, x^3=n

theorem lift_at (h : At p n) (i : ¬(p:ℤ)∣n) (j : ¬(p:ℤ)∣3) (hp : p.Prime) :
    Toric.Local p n := by
  letI := Fact.mk hp
  obtain ⟨x,e⟩ := h
  have t : (x.val:ℤ)^3 ≡ n [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa using e
  have q := Nat.prime_iff_prime_int.mp hp
  exact Toric.away_cube t.dvd
    (q.coprime_iff_not_dvd.mpr (fun v => i (t.dvd_iff.mp (dvd_pow v (by decide))))).symm
    (q.coprime_iff_not_dvd.mpr j).symm

theorem at_root (h : Toric.Local m n) (k : ℕ) :
    ∃ x : ℤ, x^3 ≡ n [ZMOD m^k] := by
  obtain ⟨x,e⟩ := h k
  exact ⟨x,Int.modEq_iff_dvd.mpr e⟩

theorem pair_crt {a b : ℤ} (h : IsCoprime a b)
    (i : Toric.ModCube a n) (j : Toric.ModCube b n) : Toric.ModCube (a*b) n := by
  obtain ⟨x,e⟩ := i
  obtain ⟨y,f⟩ := j
  obtain ⟨z,q,r⟩ := crt h x y
  exact ⟨z,(merge h (((q.pow 3).symm).trans (Int.modEq_iff_dvd.mpr e))
    (((r.pow 3).symm).trans (Int.modEq_iff_dvd.mpr f))).dvd⟩

def Supported (m n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣m → ¬(p:ℤ)∣3 ∧ ¬(p:ℤ)∣n ∧ At p n

theorem Supported.solve (s : Supported m n) (h : m≠0) :
    ∃ x : ℤ, x^3 ≡ n [ZMOD m] := by
  have k : ∀ l : ℕ, l≠0 → (l:ℤ)∣m → Toric.ModCube l n := by
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
    · intro p j hp hj _ t
      rw [Nat.cast_pow] at t ⊢
      obtain ⟨a,b,c⟩ := s p hp ((dvd_pow_self _ hj.ne').trans t)
      exact lift_at c b a hp j
    · exact fun q => (q rfl).elim
    · exact fun _ _ => ⟨0,by simp⟩
    intro a b v w c i j _ t
    rw [Nat.cast_mul] at t ⊢
    exact pair_crt (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c))
      (i (by omega) ((dvd_mul_right _ _).trans t))
      (j (by omega) ((dvd_mul_left _ _).trans t))
  obtain ⟨x,t⟩ := k m.natAbs (by omega) (Int.natAbs_dvd.mpr (dvd_refl _))
  exact ⟨x,Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mp t)⟩

theorem Supported.unit (s : Supported m n) : IsCoprime n m := by
  by_contra h
  obtain ⟨p,hp,d,e⟩ := DyadicNorm.common_prime h
  exact (s p hp e).2.1 d

#print axioms lift_at
#print axioms Supported.solve
#print axioms Supported.unit

end Solid

end ThreeCubesResearch.NX
