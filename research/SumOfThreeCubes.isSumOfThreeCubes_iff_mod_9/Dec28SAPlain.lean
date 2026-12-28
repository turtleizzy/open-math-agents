import Dec28SkewRoot

/-!
Only the explicit seed equations and prime support in the skew-return statement
are needed. The auxiliary marked congruences play no role.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid CRSplit ResidualTransfer

structure Normalized (n k C D : ℤ) (U : Vec ℤ) : Prop where
  chart : Frame n k C D (scaleTwo n ^ 2)
  re : scaleTwo n*U.r = -k^2
  lin : scaleTwo n*U.s = 2*k
  quad : scaleTwo n*U.t = 2

namespace Normalized

variable {n k C D : ℤ} {U : Vec ℤ} {P : ℕ}

theorem of_seed (h : Seed n P k C D U) : Normalized n k C D U :=
  ⟨h.chart,h.re,h.lin,h.quad⟩

theorem exists_of (big : 80*(|n|+2) < k) (sp : Split (k^3-n))
    (cp : IsCoprime (k^3-n) k) : ∃ C D : ℤ, ∃ U : Vec ℤ, Normalized n k C D U := by
  by_cases h : n%2 = 0
  · have he : scaleTwo n = 1 := if_pos h
    refine ⟨k^4+8*n*k,4*(k^3-n),⟨-k^2,2*k,2⟩,
      ⟨by rw [he]; ring,by rw [he]; ring,by rw [he]; decide,big,sp,cp⟩,?_,?_,?_⟩ <;>
      rw [he] <;> ring
  have hk : 2 ∣ k := by
    by_contra hn
    have odd : 2 ∣ k^3-n := by
      obtain ⟨u,hu⟩ : ∃ u, k = 2*u+1 := ⟨k/2,by omega⟩
      obtain ⟨v,hv⟩ : ∃ v, n = 2*v+1 := ⟨n/2,by omega⟩
      exact ⟨4*u^3+6*u^2+3*u-v,by rw [hu,hv]; ring⟩
    have := sp 2 Nat.prime_two (by exact_mod_cast odd)
    contradiction
  have he : scaleTwo n = 2 := if_neg h
  obtain ⟨u,rfl⟩ := hk
  refine ⟨4*u^4+4*n*u,(2*u)^3-n,⟨-2*u^2,2*u,1⟩,
    ⟨by rw [he]; ring,by rw [he]; ring,by rw [he]; decide,big,sp,cp⟩,?_,?_,?_⟩ <;>
    rw [he] <;> ring

theorem square (s : Normalized n k C D U) : mul n U U = ⟨C,-D,0⟩ := by
  have h : sc (scaleTwo n ^ 2) (mul n U U) =
      mul n (sc (scaleTwo n) U) (sc (scaleTwo n) U) := by
    apply Vec.ext <;> simp only [sc,mul] <;> ring
  have e : sc (scaleTwo n ^ 2) (mul n U U) =
      sc (scaleTwo n ^ 2) ⟨C,-D,0⟩ := by
    rw [h]
    apply Vec.ext <;>
      simp only [sc,mul,s.re,s.lin,s.quad,s.chart.c,mul_neg,s.chart.d] <;> ring
  apply Vec.ext
  · exact mul_left_cancel₀ s.chart.pos.ne' (congrArg Vec.r e)
  · exact mul_left_cancel₀ s.chart.pos.ne' (congrArg Vec.s e)
  exact mul_left_cancel₀ s.chart.pos.ne' (congrArg Vec.t e)

theorem reduced (s : Normalized n k C D U) :
    IsCoprime D C ∧ ∃ z : ℤ, D ∣ C+3*z^2 := by
  have hr := s.chart.reduce s.chart.units.2.2 U.r
    (by rw [← mul_pow,s.re]; ring)
  have hc := s.chart.c
  have hd := s.chart.d
  by_cases h : n%2 = 0
  · have he : scaleTwo n = 1 := if_pos h
    simp only [he,one_pow,one_mul] at hc hd
    have hk : ¬2 ∣ k := by
      intro d
      have dv := dvd_sub (dvd_pow d (by decide : 3 ≠ 0)) (show 2 ∣ n by omega)
      have := s.chart.split 2 Nat.prime_two (by exact_mod_cast dv)
      contradiction
    have ck := Int.prime_two.coprime_iff_not_dvd.mpr hk
    have ck4 : IsCoprime 4 (k^4) := by
      simpa using (ck.pow_right (n:=4)).pow_left (m:=2)
    have cc : IsCoprime 4 C := by
      apply cop_mod ck4
      exact Int.modEq_iff_dvd.mpr ⟨2*n*k,by rw [hc]; ring⟩
    exact four cc hd hr (by simpa using s.chart.split.two.pow_right (n:=2))
      (k^2) ⟨k^4+2*n*k,by rw [hc]; ring⟩
  have he : scaleTwo n = 2 := if_neg h
  rw [he] at hd
  rw [show D=k^3-n by linarith]
  exact hr

theorem data (s : Normalized n k C D U) : Data n C D U := by
  obtain ⟨cp,wp,ap⟩ := s.chart.bounds
  exact ⟨s.square,cp,s.chart.ratio.1,s.reduced.1,ap.ne',
    lt_of_le_of_lt (sq_nonneg C) wp,s.reduced.2⟩

#print axioms exists_of
#print axioms square
#print axioms reduced
#print axioms data

end Normalized
end ThreeCubesResearch.CubicBalance.SkewAlgebra
