import Dec26RemCore

/-! Two integral quadratics, with an integral cubic after division. -/
namespace ThreeCubesResearch.CuspRem

section
variable {R : Type*} [CommRing R]

def P (N a b c t : R) : R :=
  -N*(12*a*c+b^2)-t*(2*N*b*c+3*a^2)-t^2*(N*c^2+a*b)

def Q (N a b c t : R) : R :=
  18*N*(2*N*b*c^2+6*a^2*c+a*b^2)+
  t*(12*N^2*c^3+36*N*a*b*c+N*b^3+18*a^3)+
  3*t^2*(6*N*a*c^2+N*b^2*c+3*a^2*b)

def K (N a b c t : R) : R :=
  N^2*(12*a*c+b^2)^3+
  6*N*(3*a^2-N*b*c)*(18*N*b*c^3+18*a^2*c^2-6*a*b^2*c-b^4)*t-
  9*(3*a^2-N*b*c)*(-8*N^2*c^4-4*N*a*b*c^2+N*b^3*c+a^2*b^2)*t^2-
  12*(N*c^2+a*b)^3*t^3

def quartic (N a b c e t : R) : R :=
  3+K N a b c t+2*e*t*Q N a b c t+e^2*t*(t^3-12*N)

variable (N a b c e t : R)

theorem second_scale : second (12*N) (6*a) b c t= -12*P N a b c t := by
  unfold second P
  ring

theorem third_scale : third (12*N) (6*a) b c t=12*Q N a b c t := by
  unfold third Q
  ring

set_option maxHeartbeats 1000000 in
theorem divide : t*Q N a b c t^2+12*P N a b c t^3=(t^3-12*N)*K N a b c t := by
  unfold P Q K
  ring

theorem quartic_eq :
    3*(t^3-12*N)+t*(Q N a b c t+e*(t^3-12*N))^2+12*P N a b c t^3=
      (t^3-12*N)*quartic N a b c e t := by
  unfold quartic
  linear_combination divide N a b c t

end

#print axioms divide
#print axioms quartic_eq

end ThreeCubesResearch.CuspRem
