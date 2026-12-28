import Dec28OrientPrimitive
import Dec28OrientPeriod

/-! An exchangeable factor whose orientation can be fixed after the norm is known. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {P M j : ℕ} {b : ℤ} {A : Eis}

structure ActiveFactor (M j : ℕ) (A : Eis) : Prop where
  norm : A.norm=(j:ℤ)^cycleBound M
  primitive : Primitive A
  choose : ∀ D : Eis, ∃ W : Eis, Exchange M A W ∧ Aligned j D W

theorem ActiveFactor.dvd (h : ActiveFactor M j A) : (j:ℤ)∣A.norm := by
  rw [h.norm]
  exact dvd_pow_self _ (cycleBound_pos M).ne'

theorem ActiveFactor.good (h : ActiveFactor M j A) (g : Good b P j) : Good b P A.norm := by
  rw [h.norm];exact g.pow _

theorem active_factor (r : Range b P M) (g : Good b P j) :
    ∃ A : Eis, ActiveFactor M j A := by
  obtain ⟨A,a,p⟩ := g.primitive
  have e := orient_period r (show Good b P A.norm by rw [a];exact g)
  refine ⟨A^cycleBound M,by rw [map_pow,a],p.pow _,?_⟩
  intro D
  obtain ⟨W,w,q,h⟩ := g.aligned D
  have f := orient_period r (show Good b P W.norm by rw [w];exact g)
  have z := (cycleBound_pos M).ne'
  exact ⟨W^cycleBound M,⟨by rw [map_pow,map_pow,a,w],q.pow _,f.trans e.symm⟩,
    (h.pow z).restrict (dvd_pow_self _ z)⟩

#print axioms active_factor

end ThreeCubesResearch.ResidualTransfer
