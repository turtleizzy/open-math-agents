import Dec26RSFixedTwist

/-! Algebra for the degree-three and degree-six norm factors in the variable
multiplier construction. Local existence and the sieve are on paper. -/
namespace ThreeCubesResearch.RaySufficiency.Balanced

variable {R : Type*} [CommRing R]

def V (n u θ : R) := 2*n-u^2*θ+2*u*θ^2
def N₃ (n a b c : R) := a^3+n*b^3+n^2*c^3-3*n*a*b*c

theorem auxiliary {n u θ : R} (ht : θ^3=n) :
    (V n u θ)^2=4*n*(n-u^3)+(u^4+8*n*u)*θ^2 ∧
    -(V n u θ)*θ^2=n*(u^2-2*u*θ-2*θ^2) := by
  unfold V
  constructor
  · linear_combination (4*u^2*θ-4*u^3)*ht
  · linear_combination (u^2-2*u*θ)*ht

theorem factor {v a c θ J t : R} (hv : v^2=a+c*θ^2) (hj : J^2= -3) :
    (v+J*c*t)*(3*c*t^2+J*v*t-θ^2)= -v*θ^2+J*t*(a+3*c^2*t^2) := by
  linear_combination J*t*hv+c*t^2*v*hj

theorem cubicNorm {n u J T Z : R} (hj : J^2= -3)
    (hc : 3*T^2+4*(n-u^3)*Z+u^4+8*n*u=0) :
    N₃ n (u^2-J*T) (-2*u) (-2) =
      -8*(n-u^3)^2-4*(n-u^3)*(u-Z)*(3*u^2-J*T) := by
  unfold N₃
  linear_combination (J*T-3*u^2)*hc-T^2*(J*T-3*u^2)*hj

theorem quadraticNorm {n u T Z : R}
    (hc : 3*T^2+4*(n-u^3)*Z+u^4+8*n*u=0) :
    (2*(n-u^3)+(u-Z)*3*u^2)^2+3*((u-Z)*T)^2=4*(n-u^3)*(n-Z^3) := by
  linear_combination (u-Z)^2*hc

theorem totalSquare {n a c t P Z : R} (ha : n*a=P)
    (hz : P*Z= -n^2*c-3*t^2*(a+3*c^2*t^2)^2) :
    n*(P*c^2*Z+N₃ n (a+3*c^2*t^2) 0 c)=P*(a+3*c^2*t^2)^2 := by
  unfold N₃
  linear_combination n*c^2*hz+(a+3*c^2*t^2)^2*ha

theorem atZero (n u : R) :
    N₃ n (2*n) (-u^2) (2*u) = n*(8*n^2+20*n*u^3-u^6) := by
  unfold N₃
  ring

theorem localF {v w J c t : R} (hv : 2*v=2-w+2*w^2) (ht : 2*J*c*t= -3) :
    2*(v+J*c*t)=(2*w+1)*(w-1) := by
  linear_combination hv+ht

theorem localG {u v w J c t : R} (hv : 2*v=2-w+2*w^2)
    (ht : 3*J*t= -2*u^2) (hct : 3*c*t^2= -u^2) :
    3*(3*c*t^2-J*v*t-(w*u)^2)= -u^2*(1+w+w^2) := by
  linear_combination u^2*hv-v*ht+3*hct

theorem primeTransfer {n m z a b l L c C : R}
    (h : n=z^3+m*l*c) (hl : b*L=a*l) (hc : a*C=b*c) :
    a*b*n=a*b*(z^3+m*L*C) := by
  linear_combination a*b*h-a*m*C*hl-a*m*l*hc

def realPart (n h b k : R) := h^3-3*h*b^2+b^3+n*k^3
def imagPart (h b : R) := 3*h*b*(h-b)

theorem cube (n h b k w : R) (hw : w^2+w+1=0) :
    (h+w*b)^3+n*k^3=realPart n h b k+w*imagPart h b := by
  unfold realPart imagPart
  linear_combination b^2*(3*h+b*(w-1))*hw

theorem sieve (n h b k : R) :
    3*b*(b^3+n*k^3)*(n*k^3-b^3) =
      3*b*realPart n h b k*(realPart n h b k-h*(h^2-3*b^2)-(h-b)^2*(h+2*b))+
      imagPart h b*(h^2-3*b^2)*(h-b)*(h+2*b) := by
  unfold realPart imagPart
  ring

def x₀ : ℤ := 8227402971980134664648802567921378921110
def y₀ : ℤ := 12437068012846127922614644857597551622299
def z₀ : ℤ := -13555772444630202383611205447171182126120
def s₀ : ℤ := 20750326509430977240314246388698133881527

theorem exampleLevel :
    z₀^3+s₀*(x₀^2-x₀*y₀+y₀^2)= -3 ∧
    s₀=(-165131567286999808781:ℤ)^2-
       (-165131567286999808781:ℤ)*(-99857418136377325823)+
       (-99857418136377325823:ℤ)^2 ∧
    (x₀+y₀-s₀)%63=0 ∧ 0<s₀-x₀-y₀ ∧ 150*(s₀-x₀-y₀)< -z₀ := by
  norm_num [x₀,y₀,z₀,s₀]

#print axioms exampleLevel
#print axioms auxiliary
#print axioms factor
#print axioms cubicNorm
#print axioms quadraticNorm
#print axioms totalSquare
#print axioms atZero
#print axioms localF
#print axioms localG
#print axioms primeTransfer
#print axioms cube
#print axioms sieve

end ThreeCubesResearch.RaySufficiency.Balanced
