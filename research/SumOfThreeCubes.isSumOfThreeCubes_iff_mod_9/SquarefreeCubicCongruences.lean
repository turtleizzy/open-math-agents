import SimultaneousSquarefreeCubics

/-! # Squarefree values in a prescribed congruence class of parameter pairs

A binary cubic with coprime endpoint coefficients can be sieved while retaining
any prescribed parameter class at which its value is a unit. The output
parameters are arbitrarily large and lie in the same dyadic interval.
-/
namespace ThreeCubesResearch.SquarefreeCubicCongruences

open PrimeDenominatorForms

theorem in_progression (a b c d : ℤ) (ha : a ≠ 0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) {N : ℕ} (hN : 0 < N)
    (U V : ℕ) (unit : IsCoprime (N : ℤ) (form a b c d U V)) (L : ℕ) :
    ∃ u v : ℕ, L < u ∧ L < v ∧ u < 2 * v ∧ v < 2 * u ∧ u ≡ U [MOD N] ∧ v ≡ V [MOD N] ∧
      u.Coprime v ∧ form a b c d u v ≠ 0 ∧ Squarefree (form a b c d u v).natAbs ∧
        ∀ p : ℕ, p.Prime → p ≤ L → ¬(p : ℤ) ∣ form a b c d u v := by
  have localClass (p : ℕ) (hp : p.Prime) (_ : ¬p ∣ N) :
      ∃ u v : ℕ, ∀ _ : Fin 1, ¬(p : ℤ) ∣ form a b c d u v := by
    by_cases pa : (p : ℤ) ∣ a
    · have pd : ¬(p : ℤ) ∣ d := fun dv =>
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p : ℤ)).not_isUnit
          (hc.isUnit_of_dvd' pa dv)
      exact ⟨0,1,fun _ => by simpa [form] using pd⟩
    · exact ⟨1,0,fun _ => by simpa [form] using pa⟩
  obtain ⟨u,v,lu,lv,uv,vu,ru,rv,cp,all⟩ :=
    SimultaneousSquarefreeCubics.in_progression (k := 1) (by decide)
      (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => d) (fun _ => ha) (fun _ => irr)
      hN U V (fun _ => unit) localClass L
  exact ⟨u,v,lu,lv,uv,vu,ru,rv,cp,all 0⟩

#print axioms in_progression
end ThreeCubesResearch.SquarefreeCubicCongruences
