import ScaledTargetDenominators

/-! The obstruction modulo nine completely characterizes which positive
integers can be prescribed as exact factors of a denominator with a rough
squarefree cofactor in an arbitrary unit progression. -/
namespace ThreeCubesResearch.ScaledDenominatorCriterion
open ScaledTargetDenominators PrimeDenominatorClasses SumOfThreeCubes

def Admissible (n : ℤ) := ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])

private theorem cast_test (n : ℤ) : Admissible n ↔ ¬((n:ZMod 9)=4 ∨ (n:ZMod 9)=5) := by
  unfold Admissible
  have a : (n≡4 [ZMOD 9]) ↔ ((n:ZMod 9)=4) := by simpa using (ZMod.intCast_eq_intCast_iff n 4 9).symm
  have b : (n≡5 [ZMOD 9]) ↔ ((n:ZMod 9)=5) := by simpa using (ZMod.intCast_eq_intCast_iff n 5 9).symm
  rw [a,b]

theorem scaled (n : ℤ) (D : ℕ) : Admissible (n*(D:ℤ)^3) ↔ 3∣D ∨ Admissible n := by
  rw [cast_test,cast_test]
  push_cast
  have table : ∀ a b : ZMod 9, ¬(a*b^3=4 ∨ a*b^3=5) ↔ b.val%3=0 ∨ ¬(a=4 ∨ a=5) := by decide +kernel
  have digit : (D:ZMod 9).val%3=0 ↔ 3∣D := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 3∣9),Nat.dvd_iff_mod_eq_zero]
  exact (table (n:ZMod 9) (D:ZMod 9)).trans (or_congr digit Iff.rfl)

theorem necessary {kind : ℕ → Prop} {n r : ℤ} {D M L : ℕ}
    (large : 3≤L) (points : Result kind n D M r L) : Admissible (n*(D:ℤ)^3) := by
  obtain ⟨q,X,_,_,_,_,rough,rep,_⟩ := points
  have q3 : ¬3∣q := fun d => (not_lt_of_ge large) (rough 3 Nat.prime_three d)
  have h : IsSumOfThreeCubes (n*(D:ℤ)^3*(q:ℤ)^3) := by
    refine ⟨X 0,X 1,X 2,?_⟩
    rw [rep]
    push_cast
    ring
  exact ((scaled (n*(D:ℤ)^3) q).mp (mod_9_of_isSumOfThreeCubes _ h)).resolve_left q3

theorem squarefree_iff (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M) (r : ℤ)
    (unit : IsCoprime (M:ℤ) r) (L : ℕ) (large : 3≤L) :
    Result Squarefree n D M r L ↔ 3∣D ∨ Admissible n :=
  ⟨fun points => (scaled n D).mp (necessary large points),fun h =>
    ScaledTargetDenominators.squarefree n D M dp mp r unit ((scaled n D).mpr h) L⟩

theorem prime_iff (pv : TranslatedPrimeValues) (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M)
    (r : ℤ) (unit : IsCoprime (M:ℤ) r) (L : ℕ) (large : 3≤L) :
    Result Nat.Prime n D M r L ↔ 3∣D ∨ Admissible n :=
  ⟨fun points => (scaled n D).mp (necessary large points),fun h =>
    ScaledTargetDenominators.prime pv n D M dp mp r unit ((scaled n D).mpr h) L⟩

#print axioms scaled
#print axioms squarefree_iff
#print axioms prime_iff
end ThreeCubesResearch.ScaledDenominatorCriterion
