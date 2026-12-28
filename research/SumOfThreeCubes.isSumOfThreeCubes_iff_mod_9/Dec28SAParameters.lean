import Dec28SAMixed

/-! Integral chart constants and homogeneous formulas for both coordinates of the norm. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

/-- Parity-normalized constants. All are determined by n and k. -/
structure Params (n k C D : ℤ) (U : Vec ℤ) where
  seed : Normalized n k C D U
  u : ℤ
  v : ℤ
  q : ℤ
  l : ℤ
  H : ℤ
  G : ℤ
  J₀ : ℤ
  parts : Pieces n k u v
  q_eq : scaleTwo n*q = k
  l_eq : scaleTwo n ^ 3*l = k^3+8*n
  H_eq : scaleTwo n ^ 2*H = k^6+22*k^3*n+4*n^2
  G_eq : scaleTwo n*G = 4*n+5*k^3
  J_eq : scaleTwo n ^ 3*J₀ = 4*(k^3-n)*(k^3+2*n)

variable {n k C D : ℤ} {U : Vec ℤ}

theorem Normalized.params (s : Normalized n k C D U) : Nonempty (Params n k C D U) := by
  obtain ⟨u,v,p⟩ := s.pieces
  by_cases h : n%2 = 0
  · refine ⟨⟨s,u,v,k,k^3+8*n,k^6+22*k^3*n+4*n^2,4*n+5*k^3,4*(k^3-n)*(k^3+2*n),
      p,?_,?_,?_,?_,?_⟩⟩ <;> simp [scaleTwo,h]
  obtain ⟨q,rfl⟩ := s.k_even h
  refine ⟨⟨s,u,v,q,q^3+n,16*q^6+44*q^3*n+n^2,2*n+20*q^3,
    ((2*q)^3-n)*(4*q^3+n),p,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [scaleTwo,if_neg h] <;> ring

namespace Params

variable (p : Params n k C D U)

theorem prod_eq : A n C D = p.u*p.v := p.parts.product p.seed

theorem u_ne : p.u ≠ 0 := by
  have h := p.seed.data.anonzero
  rw [p.prod_eq] at h
  exact left_ne_zero_of_mul h

theorem v_ne : p.v ≠ 0 := by
  have h := p.seed.data.anonzero
  rw [p.prod_eq] at h
  exact right_ne_zero_of_mul h

theorem v_C : IsCoprime p.v C := by
  have c := p.seed.coprime_C_A
  rw [p.prod_eq] at c
  exact c.of_mul_right_right.symm

theorem v_three : IsCoprime p.v 3 := by
  have cp := cop_mod (p.seed.chart.split.three.symm.pow_right (n:=2))
    (show (k^3-n)^2 ≡ Atwo n k [ZMOD 3] from
      Int.modEq_iff_dvd.mpr ⟨30*k^3*n-3*n^2,by unfold Atwo; ring⟩)
  rw [← p.parts.second] at cp
  exact cp.of_mul_right_right.symm

theorem v_unit : IsCoprime p.v (18*k) := by
  have c := p.seed.coprime_two_A
  rw [p.prod_eq] at c
  have h : IsCoprime p.v 18 := by
    simpa using c.of_mul_right_right.symm.mul_right (p.v_three.pow_right (n:=2))
  exact h.mul_right ((p.v_C.of_isCoprime_of_dvd_right p.seed.kg_dvd).of_mul_right_left)

theorem cross :
    2*p.l*p.H*p.G = 9*C^3 + p.l*(k^3-4*n)*p.v := by
  apply mul_left_cancel₀ (pow_ne_zero 6 (scale_pos n).ne')
  rw [show scaleTwo n ^ 6*(2*p.l*p.H*p.G) =
    2*(scaleTwo n ^ 3*p.l)*(scaleTwo n ^ 2*p.H)*(scaleTwo n*p.G) by ring,
    show scaleTwo n ^ 6*(9*C^3+p.l*(k^3-4*n)*p.v) =
      9*(scaleTwo n ^ 2*C)^3+(scaleTwo n ^ 3*p.l)*(k^3-4*n)*(scaleTwo n ^ 3*p.v) by ring,
    p.seed.chart.c,p.l_eq,p.H_eq,p.G_eq,p.parts.second]
  unfold Atwo
  ring

set_option maxHeartbeats 600000 in
theorem real_raw (n k r : ℤ) :
    realBlock n (rawC n k) (rawD n k) r (-k^2) (2*k) 2 =
    (Aone n k*Atwo n k)^2 + 27*r^2*(rawC n k ^ 3*(rawC n k+r^2)^2 +
      k^2*Aone n k ^ 2*Atwo n k -
      2*k*(k^3+8*n)*(k^6+22*k^3*n+4*n^2)*Aone n k*(rawC n k+r^2)) := by
  rw [real_shift]
  unfold rawC Aone Atwo
  ring

set_option maxHeartbeats 600000 in
theorem imag_raw (n k r : ℤ) :
    imagBlock n (rawC n k) (rawD n k) r (-k^2) (2*k) 2 =
    3*r*Aone n k*(-(k*(4*n+5*k^3))*Aone n k*Atwo n k +
      (4*(k^3-n)*(k^3+2*n))*Atwo n k*(rawC n k+r^2) -
      9*rawC n k ^ 2*r^2*(rawC n k+r^2)) := by
  rw [imag_shift]
  unfold rawC Aone Atwo
  ring

include p

theorem real_eq (r : ℤ) :
    realBlock n C D r U.r U.s U.t = (p.u*p.v)^2 +
      27*r^2*(C^3*(C+r^2)^2+k*p.q*p.u^2*p.v-2*k*p.l*p.H*p.u*(C+r^2)) := by
  apply mul_left_cancel₀ (pow_ne_zero 12 (scale_pos n).ne')
  rw [← realBlock_scale,p.seed.chart.c,p.seed.chart.d,p.seed.re,p.seed.lin,p.seed.quad]
  rw [show k^4+8*n*k=rawC n k from rfl,show 4*(k^3-n)=rawD n k from rfl,real_raw]
  rw [← p.parts.first,← p.parts.second,← p.l_eq,← p.H_eq,
    show rawC n k = scaleTwo n ^ 2*C from p.seed.chart.c.symm,
    show k^2 = scaleTwo n*(k*p.q) by linear_combination -k*p.q_eq]
  ring

theorem imag_eq (r : ℤ) :
    imagBlock n C D r U.r U.s U.t = 3*r*p.u*(-(p.q*p.G)*p.u*p.v +
      p.J₀*p.v*(C+r^2)-9*C^2*r^2*(C+r^2)) := by
  apply mul_left_cancel₀ (pow_ne_zero 12 (scale_pos n).ne')
  rw [← imagBlock_scale,p.seed.chart.c,p.seed.chart.d,p.seed.re,p.seed.lin,p.seed.quad]
  rw [show k^4+8*n*k=rawC n k from rfl,show 4*(k^3-n)=rawD n k from rfl,imag_raw]
  rw [← p.parts.first,← p.parts.second,← p.G_eq,← p.J_eq,
    show rawC n k = scaleTwo n ^ 2*C from p.seed.chart.c.symm,
    show k*(scaleTwo n*p.G) = scaleTwo n ^ 2*(p.q*p.G) by
      linear_combination -scaleTwo n*p.G*p.q_eq]
  ring

#print axioms Normalized.params
#print axioms v_unit
#print axioms cross
#print axioms real_eq
#print axioms imag_eq

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra
