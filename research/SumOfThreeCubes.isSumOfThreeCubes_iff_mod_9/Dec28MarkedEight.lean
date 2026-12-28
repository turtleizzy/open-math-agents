import Dec28MarkedSmall

/-! Dyadic precision at an even level for both the inner parameter and its cubic substitution. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit ResidualTransfer

variable {n k C D t Y : ℤ} {P : ℕ} {U : Vec ℤ}

theorem odd_mod8 {x : ℤ} (h : x%2=1) : x^2 ≡ 1 [ZMOD 8] := by
  obtain ⟨j,hj⟩ : ∃ j : ℤ, x=4*j+1 ∨ x=4*j-1 := by
    by_cases e : x%4=1
    · exact ⟨x/4,Or.inl (by omega)⟩
    exact ⟨x/4+1,Or.inr (by omega)⟩
  apply Int.modEq_iff_dvd.mpr
  rcases hj with rfl|rfl
  · exact ⟨-2*j^2-j,by ring⟩
  exact ⟨-2*j^2+j,by ring⟩

theorem Seed.even_data (s : Seed n P k C D U) (hn : n%2=0) :
    D=4*(k^3-n) ∧ D ≡ 4 [ZMOD 8] ∧ C ≡ 1 [ZMOD 8] := by
  have ek : k%2=1 := by have := s.safe.mark.parity;omega
  have d : D=4*(k^3-n) := by simpa [scaleTwo,hn] using s.chart.d
  have c : C=k^4+8*n*k := by simpa [scaleTwo,hn] using s.chart.c
  refine ⟨d,?_,?_⟩
  · have a : k ≡ 1 [ZMOD 2] := ek
    have b := a.pow 3
    unfold Int.ModEq at *
    omega
  rw [c]
  have u : k^4 ≡ 1 [ZMOD 8] := by simpa [←pow_mul] using (odd_mod8 ek).pow 2
  exact (Int.modEq_iff_dvd.mpr ⟨-n*k,by ring⟩).trans u

theorem Seed.eight (s : Seed n P k C D U) (hn : n%2=0)
    (b : BaseResidue n P t) :
    C+3*(A n C D*t)^2 ≡ 4 [ZMOD 8] ∧ baseTop n C D t ≡ 4 [ZMOD 8] := by
  obtain ⟨_,d,c⟩ := s.even_data hn
  have dp : D^3 ≡ 0 [ZMOD 8] := (d.pow 3).trans (by decide)
  have an : A n C D ≡ 1 [ZMOD 8] := by
    simpa [A] using (c.pow 3).add (dp.mul_left n)
  have ts := odd_mod8 (x:=t) (by have := b.parity;unfold Int.ModEq at this;omega)
  have rs : (A n C D*t)^2 ≡ 1 [ZMOD 8] := by
    rw [mul_pow]
    simpa using (an.pow 2).mul ts
  have u : B n C D (A n C D*t) ≡ 5 [ZMOD 8] := by
    simpa [B] using (((c.pow 3).mul_left 2).sub (dp.mul_left n)).add (((c.pow 2).mul_left 3).mul rs)
  refine ⟨(c.add (rs.mul_left 3)).trans (by decide),?_⟩
  rw [baseTop,mul_pow]
  exact (c.add ((ts.mul (u.pow 2)).mul_left 3)).trans (by decide)

#print axioms Seed.eight

end ThreeCubesResearch.CubicBalance
