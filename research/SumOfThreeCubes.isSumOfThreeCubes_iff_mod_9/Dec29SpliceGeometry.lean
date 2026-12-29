import Dec29StrideVector

/-! The third intersection with a tangent line and its binary cubic. -/
namespace ThreeCubesResearch.Splice

open Stride

structure Chord (n D E : ℤ) (A B : Vec) : Prop where
  start : cube A = n * D^3
  stop : cube B = n * E^3
  tangent : polar B A = n * E * D^2
  cop : IsCoprime D E

variable {n D E a b : ℤ} {A B : Vec}

def mix (a b : ℤ) (A B : Vec) : Vec := fun i => a*A i + b*B i

theorem binomial (n a b D E : ℤ) (A B : Vec) :
    cube (mix a b A B) - n*(a*D+b*E)^3 =
    a^3*(cube A-n*D^3) + b^3*(cube B-n*E^3) +
    3*a^2*b*(polar B A-n*E*D^2) + 3*a*b^2*(polar A B-n*D*E^2) := by
  unfold cube mix polar
  ring

theorem Chord.value (p : Chord n D E A B) (e : a*D+b*E=1) :
    cube (mix a b A B) - n = a*b^2*(3*(polar A B-n*D*E^2)) := by
  have h := binomial n a b D E A B
  rw [p.start,p.stop,p.tangent,e] at h
  linear_combination h

theorem intersect {V : Vec} {L f t : ℤ} (c : cube A = n * D^3)
    (g : polar V A = n*L*D^2) (h : f=cube V-n*L^3)
    (m : t= -3*(polar A V-n*D*L^2)) (u : IsCoprime D (t*L)) :
    Chord n D (f*D+t*L) A (mix f t A V) := by
  refine ⟨c,?_,?_,by rw [add_comm];exact u.add_mul_right_right f⟩
  · apply sub_eq_zero.mp
    rw [binomial,c,g,←h]
    linear_combination f*t^2*m
  · unfold polar mix
    unfold cube at c
    unfold polar at g
    linear_combination f*c+t*g

#print axioms Chord.value
#print axioms intersect

end ThreeCubesResearch.Splice
