import Dec28DoubleStep

/-! Two arbitrary integral input coordinates, then a bounded correction and a subpolynomial correction. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n k C D t i K : ℤ} {P M : ℕ} {U : Vec ℤ} {H B : Eis}

theorem Anchor.twice (s : Anchor n P M k C D t U H) (r : Range n P M) (h : Level n)
    (eq : K=stride n C D M H) (ki : K∣i) (hB : Rel K B 0) (nb : B.norm≠0)
    (l a : ℤ) :
    let β := single n C D i U
    ∃ j x : ℤ, l≤j ∧ j≤l+3 ∧ a≤x ∧
      x≤a+28^(collisions n β.norm B (K*j)).natAbs.primeFactors.card ∧
      collisions n β.norm B (K*j)≠0 ∧
      let α := ResidualTransfer.D n ⟨1+K*x,K*j⟩ B
      Good n P α.norm ∧ Chart n k C D U M β (H*α) := by
  subst K
  obtain ⟨p,sm,_,v⟩ := s.stride_spec r
  have ne : (single n C D i U).norm≠0 := by
    intro z
    have e := (single_mark n C D U (show (210:ℤ)∣i from dvd_trans sm ki)).norm
    rw [map_one,z] at e
    exact (by decide : ¬((1:ℤ) ≡ 0 [ZMOD 210])) e
  have km := dvd_trans (ground_mod ..) (dvd_trans (dvd_mul_right ..) v)
  obtain ⟨j,g,u,nj⟩ := four_choices p n l B
  obtain ⟨x,d,f,w,rel,c⟩ := disk_step r km sm hB (dvd_mul_right _ j) ne nb nj a
  exact ⟨j,x,g,u,d,f,mul_ne_zero ne (mul_ne_zero (mul_ne_zero (by decide) nj) nb),
    w,s.act r h rfl ki w rel rfl c⟩

#print axioms Anchor.twice

end ThreeCubesResearch.CubicBalance
