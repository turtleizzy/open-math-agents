import Dec30AxesPower

/-! The precise prime-power alternative for any fast centered row on a level without an integral point. -/
namespace ThreeCubesResearch.Axes

open Stride FX.Mesh XS DyadicCount SumOfThreeCubes RootBarrier Ladder

variable {n D : ℤ} {A : Vec} {p E a b : ℕ} {T : ℕ → Vec}

theorem no_frame (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n) (hp : p.Prime) (u : (p:ℤ)∣D)
    (i : Fin 3) (w : ¬(p:ℤ)∣A i) :
    ¬Balanced (turn i A) (fun q => turn i (T q)) p b := by
  have g := f.turn i p hp.pos
  have v : Bad D (turn i A) (E*p) p :=
    ⟨hp,dvd_mul_left _ _,u,by simpa [turn] using w,no_zero g hn nd⟩
  apply threshold g v _ rate
  obtain ⟨C,N,j⟩ := s
  exact ⟨C,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (j q e)⟩

theorem one_prime_left (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (bad : ¬IsSumOfThreeCubes n) :
    ∃ (p h : ℕ) (d : ℤ) (C : Vec) (J : ℕ), p.Prime ∧ 0< h ∧ d.natAbs=p^h ∧
      Fixed n d C J T ∧ Reduced d C ∧ UnitAt C p ∧
      (∃ r : ℤ, D=r*d ∧ ∀ i, A i=r*C i) ∧
      ∀ i : Fin 3, (¬(p:ℤ)∣C i) →
        ¬Balanced (turn i C) (fun q => turn i (T q)) p b := by
  have hn (x : ℤ) : x^3≠n := fun h => bad ⟨x,0,0,by simpa using h.symm⟩
  obtain ⟨d,C,J,y,h,v,m⟩ := reduce_center f nd
  rcases denominator h s rate y hn v with z|z
  · have g := h.level
    rcases Int.natAbs_eq_iff.mp z with t|t
    · norm_num [t,cube] at g
      exact (bad ⟨C 0,C 1,C 2,g.symm⟩).elim
    · norm_num [t,cube] at g
      exact (bad ⟨-C 0,-C 1,-C 2,by linear_combination g⟩).elim
  obtain ⟨p,k,hp,l,j⟩ := (isPrimePow_nat_iff _).mp z
  have u : (p:ℤ)∣d := Int.natCast_dvd.mpr (by rw [←j];exact dvd_pow_self _ l.ne')
  exact ⟨p,k,d,C,J,hp,l,j.symm,h,v,v p hp u,m,no_frame h s rate y hn hp u⟩

#print axioms one_prime_left

end ThreeCubesResearch.Axes
