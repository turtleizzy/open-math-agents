import Dec27MxGoodPrime

/-! Combine the two congruences simultaneously at every prime. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {n k m l x y z X Y Z : ℤ}

theorem Near.move (o : Near n k m X Y Z)
    (hx : x≡X [ZMOD m]) (hy : y≡Y [ZMOD m]) (hz : z≡Z [ZMOD m]) :
    Near n k m x y z := by
  exact ⟨(((hx.pow 3).add (hy.pow 3)).add (hz.pow 3)).trans o.1,
    ((hx.add hy).neg.mul (((hx.pow 2).sub (hx.mul hz)).add (hz.pow 2))).trans o.2⟩

theorem Near.paste (o : Near n k m x y z) (u : Near n k l x y z) (hc : IsCoprime m l) :
    Near n k (m*l) x y z :=
  ⟨Int.modEq_iff_dvd.mpr (hc.mul_dvd o.1.dvd u.1.dvd),
    Int.modEq_iff_dvd.mpr (hc.mul_dvd o.2.dvd u.2.dvd)⟩

theorem all_of_live (h : ∀ p : ℕ, p.Prime → Live n k p) : All n k := by
  have aux (a : ℕ) : a≠0 → ∃ x y z, Near n k a x y z := by
    induction a using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p j hp =>
      intro _
      rw [Nat.cast_pow]
      exact h p hp j
    | coprime a b ha hb hab ia ib =>
      intro _
      obtain ⟨x₁,y₁,z₁,e₁⟩ := ia (by omega)
      obtain ⟨x₂,y₂,z₂,e₂⟩ := ib (by omega)
      have hc : IsCoprime (a:ℤ) b := by simpa [Int.isCoprime_iff_nat_coprime] using hab
      obtain ⟨x,hx₁,hx₂⟩ := crt hc x₁ x₂
      obtain ⟨y,hy₁,hy₂⟩ := crt hc y₁ y₂
      obtain ⟨z,hz₁,hz₂⟩ := crt hc z₁ z₂
      rw [Nat.cast_mul]
      exact ⟨x,y,z,(e₁.move hx₁ hy₁ hz₁).paste (e₂.move hx₂ hy₂ hz₂) hc⟩
  intro m hm
  obtain ⟨x,y,z,o⟩ := aux m.natAbs (by omega)
  exact ⟨x,y,z,o.reduce (by simp)⟩

def Cover (n m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣m → 500<p ∧ ¬(p:ℤ)∣n

def CubeOn (m n k : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣m → (p:ℤ)∣k → ∃ z : ℤ, z^3 ≡ n [ZMOD p]

theorem complete (o : Live n k m) (cover : Cover n m) (roots : CubeOn m n k) :
    All n k := by
  apply all_of_live
  intro p hp
  by_cases h : (p:ℤ)∣m
  · exact o.factor h
  let _ : Fact p.Prime := ⟨hp⟩
  exact of_ordinary (cover p hp h).1 (cover p hp h).2 (roots p hp h)

#print axioms complete
end ThreeCubesResearch.GUCone.Approx.Fixed
