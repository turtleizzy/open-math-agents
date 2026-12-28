import Dec28SASeed

/-! Coprime sixth-degree factors of A in the normalized split chart. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid CRSplit ResidualTransfer

def Aone (n k : ℤ) := k^6+8*n^2
def Atwo (n k : ℤ) := k^6+88*k^3*n-8*n^2

structure Pieces (n k a b : ℤ) : Prop where
  first : scaleTwo n ^ 3*a = Aone n k
  second : scaleTwo n ^ 3*b = Atwo n k

variable {n k C D a b : ℤ} {U : Vec ℤ}

theorem scale_pos (n : ℤ) : 0 < scaleTwo n := by
  unfold scaleTwo
  split <;> decide

theorem Normalized.k_even (s : Normalized n k C D U) (h : n%2 ≠ 0) : 2 ∣ k := by
  have hs := s.re
  rw [show scaleTwo n=2 by exact if_neg h] at hs
  exact Int.prime_two.dvd_of_dvd_pow (show 2 ∣ k^2 from ⟨-U.r,by linarith⟩)

theorem Normalized.pieces (s : Normalized n k C D U) : ∃ a b : ℤ, Pieces n k a b := by
  by_cases h : n%2=0
  · exact ⟨Aone n k,Atwo n k,by constructor <;> simp [scaleTwo,h]⟩
  obtain ⟨v,rfl⟩ := s.k_even h
  refine ⟨8*v^6+n^2,8*v^6+88*v^3*n-n^2,?_⟩
  constructor <;> simp only [scaleTwo,if_neg h,Aone,Atwo] <;> ring

theorem Normalized.kg_dvd (s : Normalized n k C D U) : k*scaleTwo n ∣ C := by
  have hc := s.chart.c
  by_cases h : n%2=0
  · simp only [scaleTwo,if_pos h,one_pow,one_mul] at hc ⊢
    exact ⟨k^3+8*n,by rw [hc]; ring⟩
  obtain ⟨v,rfl⟩ := s.k_even h
  simp only [scaleTwo,if_neg h] at hc ⊢
  exact ⟨v^3+n,by linarith only [hc]⟩

theorem Normalized.coprime_n (s : Normalized n k C D U) : IsCoprime n C := by
  have hn := s.chart.units.1
  have h := cop_mod (hn.pow_right (n:=4))
    (show k^4 ≡ scaleTwo n ^ 2*C [ZMOD n] from
      Int.modEq_iff_dvd.mpr ⟨8*k,by linear_combination s.chart.c⟩)
  exact h.of_mul_right_right

theorem Normalized.coprime_C_A (s : Normalized n k C D U) : IsCoprime C (A n C D) := by
  apply cop_mod (s.coprime_n.symm.mul_right (s.data.cop.symm.pow_right (n:=3)))
  exact Int.modEq_iff_dvd.mpr ⟨C^2,by unfold A; ring⟩

theorem Normalized.coprime_n_A (s : Normalized n k C D U) : IsCoprime n (A n C D) := by
  apply cop_mod (s.coprime_n.pow_right (n:=3))
  exact Int.modEq_iff_dvd.mpr ⟨D^3,by unfold A; ring⟩

theorem Normalized.coprime_two_A (s : Normalized n k C D U) :
    IsCoprime 2 (A n C D) := by
  by_cases h : n%2=0
  · have hd := s.chart.d
    simp only [scaleTwo,if_pos h,one_pow,one_mul] at hd
    exact s.data.coprime_A.of_isCoprime_of_dvd_left ⟨2*(k^3-n),by rw [hd];ring⟩
  have he : 2 ∣ C := by
    have hc := s.kg_dvd
    rw [show scaleTwo n=2 from if_neg h] at hc
    exact dvd_trans (dvd_mul_left ..) hc
  exact s.coprime_C_A.of_isCoprime_of_dvd_left he

theorem Pieces.product (p : Pieces n k a b) (s : Normalized n k C D U) :
    A n C D = a*b := by
  apply mul_left_cancel₀ (pow_ne_zero 6 (scale_pos n).ne')
  rw [← seed_A s,show scaleTwo n ^ 6*(a*b) =
    (scaleTwo n ^ 3*a)*(scaleTwo n ^ 3*b) by ring,p.first,p.second]
  unfold A rawC rawD Aone Atwo
  ring

theorem Pieces.size (p : Pieces n k a b) : k^6 ≤ 8*a := by
  have h := p.first
  unfold Aone scaleTwo at h
  split at h <;> norm_num at h <;> nlinarith [sq_nonneg n,show 0 ≤ k^6 by positivity]

theorem Pieces.large (p : Pieces n k a b) (s : Normalized n k C D U) : 1 < a := by
  have h := s.chart.big
  have k₀ : 2 ≤ k := by linarith [abs_nonneg n]
  have k₁ := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) k₀ 6
  linarith only [k₁,p.size]

theorem Pieces.coprime (p : Pieces n k a b) (s : Normalized n k C D U) :
    IsCoprime a b := by
  have ht : IsCoprime b 3 := by
    have cp := cop_mod (s.chart.split.three.symm.pow_right (n:=2))
      (show (k^3-n)^2 ≡ Atwo n k [ZMOD 3] from
        Int.modEq_iff_dvd.mpr ⟨30*k^3*n-3*n^2,by unfold Atwo; ring⟩)
    rw [← p.second] at cp
    exact cp.of_mul_right_right.symm
  have c₂ := s.coprime_two_A
  have cn := s.coprime_n_A
  rw [p.product s] at c₂ cn
  have c₆ : IsCoprime b 6 := by
    simpa using c₂.of_mul_right_right.symm.mul_right ht
  have cp : IsCoprime b (7776*n^3) := by
    simpa using (c₆.pow_right (n:=5)).mul_right (cn.of_mul_right_right.symm.pow_right (n:=3))
  have he : 7776*n^3 ≡ ((11*k^3+970*n)*scaleTwo n ^ 3)*a [ZMOD b] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(11*k^3+2*n)*scaleTwo n ^ 3,?_⟩
    have e₁ := p.first
    have e₂ := p.second
    unfold Aone at e₁
    unfold Atwo at e₂
    linear_combination (11*k^3+970*n)*e₁ - (11*k^3+2*n)*e₂
  exact (cop_mod cp he).of_mul_right_right.symm

theorem Normalized.root_identity (s : Normalized n k C D U) :
    (k^3-4*n)^2+C*(k*scaleTwo n)^2 = 2*Aone n k := by
  unfold Aone
  linear_combination k^2 * s.chart.c

#print axioms Normalized.pieces
#print axioms Normalized.coprime_C_A
#print axioms Pieces.product
#print axioms Pieces.size
#print axioms Pieces.coprime
#print axioms Normalized.root_identity

end ThreeCubesResearch.CubicBalance.SkewAlgebra
