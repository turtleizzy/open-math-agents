import Dec28FractionPath
import Dec28MarkedSetup

/-! Freeze the integral data before selecting either moving factor. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t i : ℤ} {P M : ℕ} {U : Vec ℤ} {H : Eis}

def ground (n C D : ℤ) (M : ℕ) := guardValue n C D * (4*(M:ℤ))

structure Anchor (n : ℤ) (P M : ℕ) (k C D t : ℤ) (U : Vec ℤ) (H : Eis) : Prop where
  seed : Seed n P k C D U
  base : BaseResidue n P t
  mark : Mark n M k t H
  good : Good n P H.norm
  cop : IsCoprime H.norm (ground n C D M)

theorem Seed.ground_ne (s : Seed n P k C D U) (r : Range n P M) : ground n C D M ≠ 0 := by
  have p := r.pos
  exact mul_ne_zero (mul_ne_zero s.data.cpos.ne'
    (mul_ne_zero s.data.dpos.ne' s.data.anonzero)) (by positivity)

theorem anchor (r : Range n P M) (h : Level n) :
    ∃ (k C D t : ℤ) (U : Vec ℤ) (H : Eis), Anchor n P M k C D t U H := by
  obtain ⟨Q,hq,g⟩ := initiate r h
  obtain ⟨_,_,k,_,w,_⟩ := begin_curve r.ne Q
  obtain ⟨t,T,ht,m,u,_⟩ := g w
  obtain ⟨C,D,U,s⟩ := (w.down hq).seed
  obtain ⟨H,a,_,e⟩ := u (max P (ground n C D M).natAbs)
  refine ⟨k,C,D,t,U,H,s,ht,?_,a.weaken (le_max_left ..),
    (a.separate (s.ground_ne r) (le_max_right ..)).symm⟩
  intro _ _ _ _ _ _ _ _ _ z ek et v y
  exact m z ek et (v.trans e) y

#print axioms anchor

end ThreeCubesResearch.CubicBalance
