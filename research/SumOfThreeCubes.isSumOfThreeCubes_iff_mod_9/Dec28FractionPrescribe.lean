import Dec28FractionMove

/-! A free denominator, a free vertical parameter and a nearly prescribed horizontal parameter. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n k C D t i K b : ℤ} {P M : ℕ} {U : Vec ℤ} {H : Eis}

def stride (n C D : ℤ) (M : ℕ) (H : Eis) := |210*n*(ground n C D M*H.norm)|

theorem Anchor.stride_spec (s : Anchor n P M k C D t U H) (r : Range n P M) :
    0<stride n C D M H ∧ 210∣stride n C D M H ∧ 3*n∣stride n C D M H ∧
    ground n C D M*H.norm∣stride n C D M H := by
  unfold stride
  simp only [dvd_abs]
  exact ⟨abs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) r.ne)
    (mul_ne_zero (s.seed.ground_ne r) s.good.pos.ne')),
    dvd_mul_of_dvd_left (dvd_mul_right ..) _,
    dvd_mul_of_dvd_left (mul_dvd_mul_right (by decide : (3:ℤ)∣210) _) _,dvd_mul_left ..⟩

theorem Anchor.prescribe (s : Anchor n P M k C D t U H) (r : Range n P M) (h : Level n)
    (eq : K=stride n C D M H) (ki : K∣i) (kb : K∣b) (nb : b≠0) (l : ℤ) :
    let β := single n C D i U
    ∃ x : ℤ, l≤x ∧ x≤l+28^(β.norm*b).natAbs.primeFactors.card ∧
      ∃ j : ℤ, ∀ u : ℤ, j ≡ u [ZMOD 4*M*β.norm*(k^3-n)*(H.norm*mass n (1+K*x) b)] →
        ∃ (Y d : ℤ) (X : Eis), D*Y=baseTop n C D u ∧
          β*X=H*numerator n (1+K*x) b*single n C D u U ∧
          Y^3-n=d*X.norm ∧ ell X ≡ d [ZMOD M] := by
  subst K
  have hn := r.ne
  obtain ⟨_,sm,hk,f⟩ := s.stride_spec r
  have ne : (single n C D i U).norm≠0 := by
    intro z
    have e := (single_mark n C D U (show (210:ℤ)∣i from dvd_trans sm ki)).norm
    rw [map_one,z] at e
    exact (by decide : ¬((1:ℤ) ≡ 0 [ZMOD 210])) e
  obtain ⟨x,a,c,d,g⟩ := move sm hk kb ne nb l
  refine ⟨x,a,c,s.realize r h (dvd_trans f ki) ?_ ?_ ?_ g rfl d⟩
  · exact Int.modEq_iff_dvd.mpr (by simpa using dvd_mul_of_dvd_left f (-x))
  · exact Int.modEq_iff_dvd.mpr (by simpa using dvd_trans f kb)
  unfold mass
  positivity

#print axioms Anchor.prescribe

end ThreeCubesResearch.CubicBalance
