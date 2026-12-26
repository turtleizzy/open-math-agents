import Dec26FlexClass

/-! The quartic arising by varying one difference on a tangent. -/
namespace ThreeCubesResearch.Flex

def penL (s k r : ℚ) := -(8*k*s^2+9*r^2)/12
def penA (s k r : ℚ) := s*(2*k^2*s+3*r)/6

variable {s k r u b d : ℚ}

theorem pencil
    (e : 3*(d^2+3*r^2)=4*s*(s*k-3*u))
    (f : (s-3*k*r)*r+b*d=2*u^2) :
    (d/2)^2+s*(u-s*k)=penL s k r ∧
    (u-s*k)^2-(d/2)*(b+k*d)=penA s k r ∧
    4*(u-s*k)^3+s*(s^2+3*(b+k*d)^2)=
      4*u^3+s*((s-3*k*r)^2+3*b^2) := by
  unfold penL penA
  constructor
  · linear_combination e/12
  constructor
  · linear_combination -f/2-k*e/6
  · linear_combination s*k^2*e+6*s*k*f

theorem pencil_class {n : ℚ}
    (e : 3*(d^2+3*r^2)=4*s*(s*k-3*u))
    (f : (s-3*k*r)*r+b*d=2*u^2)
    (hn : 4*n=4*u^3+s*((s-3*k*r)^2+3*b^2)) :
    let l := penL s k r
    let i := l^2-s^2*penA s k r
    let j := s^3*(4*n-s^3)-4*l^3+12*l*i
    form i j ((d/2)^2)=0 := by
  obtain ⟨hl,ha,he⟩ := pencil e f
  let h := s*(u-s*k)
  let g := s^2*(b+k*d)
  have hi : (penL s k r)^2-s^2*penA s k r=first h g (d/2) := by
    rw [←hl,←ha]
    unfold first skew h g
    ring
  have hv : 4*h^3+3*g^2=s^3*(4*n-s^3) := by
    unfold h g
    linear_combination s^3*he-s^3*hn
  obtain ⟨eq,_,hj⟩ := line_data h g (d/2)
  have hL : (d/2)^2+h=penL s k r := hl
  dsimp only at hj ⊢
  rw [hL,hv] at hj
  rw [hi,show s^3*(4*n-s^3)-4*penL s k r^3+12*penL s k r*first h g (d/2)=
    second h g (d/2) by linear_combination -hj]
  exact eq

theorem pen_relation (s k r : ℚ) :
    (3*penA s k r-(k*s)^2)^2+2*k*s^4+3*penL s k r*s^2=0 := by
  unfold penA penL
  ring

#print axioms pencil
#print axioms pencil_class
#print axioms pen_relation

end ThreeCubesResearch.Flex
