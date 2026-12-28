import Dec28SampleApply
import Dec28DoublePrescribe

/-! The norm and the trace each yield a linear identity after clearing the denominator. -/
namespace ThreeCubesResearch.SampleHeight

open EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {β γ X V : Eis} {a n d y g : ℤ}

theorem clear_pair (eq : (a:Eis)^2*β*X=γ*V) :
    a^2*β.norm*ell X=ell (γ*star β*V) ∧
    a^4*β.norm*X.norm=γ.norm*V.norm := by
  have p : (β.norm:Eis)=β*star β := by simpa using algebraMap_norm_eq_mul_star β
  have q : γ*star β*V=(↑(a^2*β.norm:ℤ):Eis)*X := by
    rw [show γ*star β*V=γ*V*star β by ring,←eq,Int.cast_mul,Int.cast_pow,p]
    ring
  constructor
  · rw [q]
    generalize a^2*β.norm=w
    simp [ell]
    ring
  have e := congrArg QuadraticAlgebra.norm eq
  rw [map_mul,map_mul,map_pow,norm_intCast,Int.cast_id,map_mul] at e
  linear_combination e

theorem scalar (eq : (a:Eis)^2*β*X=γ*V)
    (z : y^3-n=ell X*X.norm) (nv : V.norm≠0)
    (f : g*V.norm=(d*a^2)^3*(y^3-n)) :
    g*β.norm^2=d^3*γ.norm*ell (γ*star β*V) := by
  obtain ⟨p,q⟩ := clear_pair eq
  apply mul_right_cancel₀ nv
  rw [←p]
  rw [z] at f
  linear_combination β.norm^2*f + d^3*a^2*β.norm*ell X*q

#print axioms scalar

end ThreeCubesResearch.SampleHeight
