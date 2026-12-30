import Dec30SupportStep

/-! Isolate the exceptional prime case with a prime progression step for the exact signed target. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

open SumOfThreeCubes

variable {a : ℕ}

/-- The only possible obstruction at a missing level. The step is exactly p. -/
def Exceptional (n : ℤ) (a b : ℕ) :=
  (∀ y : ℤ, y^3≠n) ∧
  ∃ (p h : ℕ) (D : ℤ) (A : Vec) (T : ℕ → Vec),
    p.Prime ∧ 0< h ∧ D.natAbs=p^h ∧ (¬(p:ℤ)∣A 0) ∧
    Fixed n D A p T ∧ Slow a b T ∧ ¬Balanced A T p b

theorem last_case (r : 5*a<2*b) (u : AtRate n a b) (bad : ¬IsSumOfThreeCubes n) :
    Exceptional n a b := by
  obtain ⟨T,row,⟨D,A,E,nd,ep,g⟩,s⟩ := u
  have f := of_progression row ep g
  have hn (x : ℤ) : x^3≠n := fun h => bad ⟨x,0,0,by simpa using h.symm⟩
  obtain ⟨p,h,d,C,J,hp,l,z,t,_,⟨i,v⟩,_,q⟩ := one_prime_left f s r nd bad
  have dv : (p:ℤ)∣d := Int.natCast_dvd.mpr (by rw [z];exact dvd_pow_self _ l.ne')
  have dp : d≠0 := Int.natAbs_pos.mp (z.symm ▸ pow_pos hp.pos h)
  have w := step_prime t s r dp hn hp ⟨i,active_at_denominator dv v⟩
  refine ⟨hn,p,h,d,turn i C,(fun j => turn i (T j)),hp,l,z,by simpa [turn] using v,
    by simpa only [mul_one] using w.turn i 1 Nat.one_pos,?_,q i v⟩
  obtain ⟨K,N,o⟩ := s
  exact ⟨K,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (o q e)⟩

theorem rate_iff (n : ℤ) (r : 5*a<2*b) :
    AtRate n a b ↔ IsSumOfThreeCubes n ∨ Exceptional n a b := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr (last_case r h)
  · rintro (⟨x,y,z,e⟩|⟨_,p,h,D,A,T,hp,_,d,_,w,g,_⟩)
    · exact attained ⟨x,y,z,e.symm⟩ _ _
    · have nd : D≠0 := Int.natAbs_pos.mp (d.symm ▸ pow_pos hp.pos h)
      exact ⟨T,w.row,⟨D,A,p,nd,w.pos,w.close⟩,g⟩

theorem reduction (r : 5*a<2*b)
    (solve : ∀ n : ℤ, Exceptional n a b → IsSumOfThreeCubes n) :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    ∀ n : ℤ, AtRate n 1 2 → AtRate n a b := by
  constructor
  · exact fun h n g => (Support.rate_iff n r).mpr (Or.inl ((h n).mpr ((upper_iff n).mp g)))
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun z => ?_⟩
    exact ((Support.rate_iff n r).mp (h n ((upper_iff n).mpr z))).elim id (solve n)

#print axioms last_case
#print axioms rate_iff
#print axioms reduction

end ThreeCubesResearch.Support
