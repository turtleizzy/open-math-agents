import Dec29OrbitLine

/-! Expansion of the linear equation in two integral projections. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

variable {a b c : Eis} {m L : ℤ}

private theorem cast_trace (q : a*b=direct m c.norm) :
    a.norm*tr (b*c) = tr (direct m c.norm*star a*c) := by
  have t : (a.norm:Eis)*(b*c)=direct m c.norm*star a*c := by
    rw [←q,NormGrid.norm_eis]
    ring
  rw [←t]
  simp [tr]
  ring

private theorem cast_offset (q : a*b=direct m c.norm) :
    a.norm^2*step (offset a b c) =
    step ((a.norm:Eis)*c^2*a*star (direct m c.norm)-direct m c.norm^2*star a^3) := by
  have t : ((a.norm^2:ℤ):Eis)*offset a b c =
      (a.norm:Eis)*c^2*a*star (direct m c.norm)-direct m c.norm^2*star a^3 := by
    rw [Int.cast_pow,←q,NormGrid.norm_eis,offset,star_mul]
    ring
  rw [←t]
  generalize a.norm^2=v
  simp [step]
  ring

theorem coeff (q : a*b=direct m c.norm) :
    a.norm*tr (b*c)=c.norm*H a c-3*m*g a c := by
  rw [cast_trace q]
  simp [H,h,g,direct,tr]
  ring

set_option maxHeartbeats 2300000 in
theorem constant (q : a*b=direct m c.norm) :
    a.norm^2*step (offset a b c)+a.norm*tr (b*c)*f a c =
      3*m*(d a c*h a c-m*P a) := by
  rw [cast_trace q,cast_offset q]
  simp [direct,tr,step,d,f,P,h,norm_formula,pow_succ]
  ring

theorem short (q : a*b=direct m c.norm) (bal :
    (a.norm+tr (b*c))*L=step (offset a b c)-(a^2*c).im) :
    (a.norm^2+c.norm*H a c-3*m*g a c)*sum a c L =
      3*m*(d a c*h a c-m*P a) := by
  rw [add_sub_assoc,←coeff q,←constant q,sum]
  unfold f
  linear_combination a.norm^2*bal

#print axioms coeff
#print axioms constant
#print axioms short

end Line

end ThreeCubesResearch.FOrbit
