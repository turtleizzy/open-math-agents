import Dec28MarkedRotation
import Dec28RelativeGrowth

/-! A split curve with a prescribed correction and an arbitrarily small transverse component. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
open CRSplit

structure Setup (n : ℤ) (P M : ℕ) (a b c β : ℤ) (S : Eis) : Prop where
  pos : 0<a
  start : rawGuard n c ≠ 0
  curve_ok : ∀ i : ℤ, 80*(|n| +2)<curve a b c i → SafeRow n P (curve a b c i)
  base : BaseResidue n P β
  mark : Mark n M c β S
  good : Good n P S.norm
  guard : IsCoprime S.norm (rawGuard n c)
  off : difference S≠0

theorem begin_curve (hn : n≠0) (Q : ℕ) :
    ∃ a b c : ℤ, 0<a ∧ SafeRow n Q c ∧
      ∀ i : ℤ, 80*(|n| +2)<curve a b c i → SafeRow n Q (curve a b c i) := by
  obtain ⟨a,b,c,pa,h⟩ := Full.guarded_progression hn Q
  obtain ⟨j,hj⟩ := (beyond (curve_growth a b c 1) (by decide)
    (by positivity) (80*(|n| +2))).exists
  have h₀ : 80*(|n| +2)<a*(j:ℤ)^2+b*j+c := by simpa [curve] using hj
  refine ⟨a,2*a*j+b,a*(j:ℤ)^2+b*j+c,pa,⟨(h j).1,(h j).2,h₀⟩,?_⟩
  intro i
  rw [show curve a (2*a*j+b) (a*(j:ℤ)^2+b*j+c) i=a*(i+j)^2+b*(i+j)+c by
    unfold curve;ring]
  exact fun h' => ⟨(h _).1,(h _).2,h'⟩

theorem setup (r : Range n P M) (l : Level n) {R : ℤ} (p : 1≤R) :
    ∃ (a b c β : ℤ) (S : Eis), Setup n P M a b c β S ∧ 3*R^2*difference S^2≤S.norm := by
  obtain ⟨Q,hq,g⟩ := initiate r l
  obtain ⟨a,b,c,pa,s,h⟩ := begin_curve r.ne Q
  obtain ⟨t,H,ht,m,u,o⟩ := g s
  have q := guard_nonzero s.mark s.big
  obtain ⟨S,good,e,off,am⟩ := small_angle r p u o (max P (rawGuard n c).natAbs)
  refine ⟨a,b,c,t,S,⟨pa,q,fun i hi => (h i hi).down hq,ht,?_,
    good.weaken (le_max_left ..),(good.separate q (le_max_right ..)).symm,off⟩,am⟩
  intro _ _ _ _ _ _ _ _ _ seed ek et hT w
  exact m seed ek et (hT.trans e) w

#print axioms setup

end ThreeCubesResearch.CubicBalance
