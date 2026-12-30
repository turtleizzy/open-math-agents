import Dec30AxesLast

/-! A reduction of the signed conjecture with balance only for prime-power denominators. -/
namespace ThreeCubesResearch.Axes

open Stride FX.Mesh XS DyadicCount SumOfThreeCubes RootBarrier Ladder

variable {a b : ℕ}

/-- A sharp rate with no balance requirement except at a prime-power denominator. -/
def Wide (n : ℤ) (a b : ℕ) :=
  ∃ (T : ℕ → Vec) (D : ℤ) (A : Vec) (E : ℕ), Row n T ∧ 0< D ∧ 0< E ∧
    (∀ r : ℕ, Seven.anchored D A T (1+E*r)) ∧ Slow a b T ∧ Reduced D A ∧
    (IsPrimePow D.natAbs → Ladder.Regular D A T b)

theorem wide_iff (n : ℤ) (r : 5*a<2*b) :
    Wide n a b ↔ IsSumOfThreeCubes n := by
  constructor
  · rintro ⟨T,D,A,E,row,d,e,g,s,v,w⟩
    by_cases z : ∃ y : ℤ, y^3=n
    · obtain ⟨y,h⟩ := z
      exact ⟨y,0,0,by simpa using h.symm⟩
    push Not at z
    have f := of_progression row e g
    have m : D=1 := by
      rcases denominator f s r d.ne' z v with h|h
      · omega
      · exact Ladder.integral f d z (w h) s r
    have t := f.level
    rw [m,one_pow,mul_one] at t
    exact ⟨A 0,A 1,A 2,t.symm⟩
  · rintro ⟨x,y,z,g⟩
    let V : Vec := ![x,y,z]
    have e : cube V=n := g.symm
    have u (p : ℕ) (hp : p.Prime) (h : (p:ℤ)∣1) : False :=
      hp.not_dvd_one (by simpa using Int.natCast_dvd.mp h)
    refine ⟨fun _ => V,1,V,1,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [e]⟩,
      by decide,by decide,fun _ i => by simp,⟨sz V^b,0,fun q v => ?_⟩,
      fun p h d => (u p h d).elim,fun _ p h d => (u p h d).elim⟩
    exact le_mul_of_one_le_right (pow_nonneg (sz_nonneg V) _) (one_le_pow₀ (by omega))

theorem variable_iff :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    ∀ n : ℤ, AtRate n 1 2 → ∃ a b : ℕ, 5*a<2*b ∧ Wide n a b := by
  constructor
  · intro h n g
    exact ⟨0,1,by decide,(wide_iff n (by decide : 5*0<2*1)).mpr ((h n).mpr ((upper_iff n).mp g))⟩
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun g => ?_⟩
    obtain ⟨a,b,r,s⟩ := h n ((upper_iff n).mpr g)
    exact (wide_iff n r).mp s

#print axioms wide_iff
#print axioms variable_iff

end ThreeCubesResearch.Axes
