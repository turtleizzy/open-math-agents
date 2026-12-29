import Dec29QuadLiftFamily

/-! A universal choice at each nonzero admissible level, avoiding any prescribed finite set of primes. -/
namespace ThreeCubesResearch.QuadLift

open Stride UniformPrimeProgressions

theorem center {n : ℤ} (nz : n≠0) (ok : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (m : ℕ) (v : 0< m) :
    ∃ (D : ℤ) (A : Vec), Good n D A ∧ IsCoprime D (m:ℤ) := by
  obtain ⟨D,A,u,h,s,r⟩ := finite_avoidance nz ok (m*2*3*n.natAbs) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  have d : IsCoprime D n :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      simpa only [Int.natAbs_natCast] using (Int.isCoprime_iff_nat_coprime.mp h.of_mul_left_right.symm))
  have t := h.of_mul_left_left
  exact ⟨D,A,⟨u,s,t.of_mul_left_left.of_mul_left_right.symm,t.of_mul_left_right.symm,d,r⟩,
    t.of_mul_left_left.of_mul_left_left.symm⟩

theorem universal {n : ℤ} (nz : n≠0) (ok : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (m : ℕ) (v : 0< m) :
    ∃ (D : ℤ) (A : Vec) (C : ℤ) (T : ℕ → Vec),
      Good n D A ∧ IsCoprime D (m:ℤ) ∧ Family n D A C T := by
  obtain ⟨D,A,h,c⟩ := center nz ok m v
  obtain ⟨C,T,f⟩ := h.all
  exact ⟨D,A,C,T,h,c,f⟩

#print axioms center
#print axioms universal

end ThreeCubesResearch.QuadLift
