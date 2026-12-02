import CubicPath

/-! Tangent discriminant and Richmond branch, binary nodal cubic interpolation,
balanced ideal-factor combinatorics, and an exact two-child descent. -/
namespace ThreeCubesResearch.NodalTorusFactorDescent
open CubicPath

theorem hessian {R : Type*} [CommRing R] (a b c n d : R) (eqn : a^3+b^3+c^3=n*d^3) :
    (a*b*(a^3+b^3))*(a*c*(a^3+c^3))-(a*b^2*c^2)^2 = a^5*b*c*n*d^3 := by
  linear_combination a^5*b*c*eqn

theorem richmond (T : ℤ) :
    (1+T)*(T^2-T+1)=1+T^3 ∧ 3*T*(1-T)= -3*T*(T-1) ∧
    (1+(1:ℤ))*(1^2-1+1)=2 ∧ 3*(1:ℤ)-1-1^3=1 := by
  constructor; · ring
  constructor; · ring
  norm_num

def quad {R : Type*} [CommRing R] (s k u v : R) := u^2-s*u*v+k*v^2
def cubic {R : Type*} [CommRing R] (a b c d u v : R) :=
  a*u^3+b*u^2*v+c*u*v^2+d*v^3
def remainderX {R : Type*} [CommRing R] (s k a b c : R) := a*(s^2-k)+b*s+c
def remainderY {R : Type*} [CommRing R] (s k a b d : R) := d-k*(b+s*a)

theorem division {R : Type*} [CommRing R] (s k a b c d u v : R) :
    cubic a b c d u v = quad s k u v*(a*u+(b+s*a)*v)+
      v^2*(remainderX s k a b c*u+remainderY s k a b d*v) := by
  dsimp [cubic,quad,remainderX,remainderY]
  ring

/-- A scalar relation between remainders gives the line on the plane nodal model
with projective coordinates [u*quad : v*quad : cubic]. -/
theorem line_of_remainders {R : Type*} [CommRing R]
    (s k a b c d A B C D h : R)
    (rx : remainderX s k A B C=h*remainderX s k a b c)
    (ry : remainderY s k A B D=h*remainderY s k a b d) (u v : R) :
    cubic A B C D u v = (A-h*a)*(u*quad s k u v)+
      (B+s*A-h*(b+s*a))*(v*quad s k u v)+h*cubic a b c d u v := by
  rw [division s k A B C D,division s k a b c d,rx,ry]
  ring

/-- The greedy extraction works on ideals, elements, or any commutative monoid. -/
theorem balanced_factor {A : Type*} [CommMonoid A] (N : A →* ℕ) (base cap : ℕ)
    (positive : 1≤base) (room : base^2≤cap) (xs : List A)
    (large : base≤N xs.prod) (atoms : ∀ x ∈ xs,N x≤cap) :
    ∃ a b : A, xs.prod=a*b ∧ base≤N a ∧ N a≤cap := by
  induction xs with
  | nil =>
    refine ⟨1,1,by simp,by simpa using large,?_⟩
    simp only [map_one]
    nlinarith [Nat.zero_le (base-1)]
  | cons x xs ih =>
    by_cases small : base≤N x
    · exact ⟨x,xs.prod,rfl,small,atoms x (by simp)⟩
    by_cases tail : base≤N xs.prod
    · obtain ⟨a,b,h,lower,upper⟩ := ih tail (fun y hy => atoms y (by simp [hy]))
      exact ⟨a,x*b,by simp [List.prod_cons,h,mul_left_comm],lower,upper⟩
    · refine ⟨(x::xs).prod,1,by simp,large,?_⟩
      simp only [List.prod_cons,map_mul]
      exact (Nat.mul_le_mul (by omega : N x≤base) (by omega : N xs.prod≤base)).trans (by simpa [pow_two] using room)

def childOne : Point ℤ := ![11,-32,33,5]
def childTwo : Point ℤ := ![-7,-14,15,2]
def parent : Point ℤ := ![19,-124,129,19]

theorem prime_example :
    On 36 childOne ∧ On 36 childTwo ∧ On 36 parent ∧
    (∀ i : Fin 4, chord 36 childOne childTwo i=(324:ℤ)*parent i) ∧
    childOne 3*childTwo 3<parent 3 := by
  unfold On
  decide +kernel

#print axioms hessian
#print axioms richmond
#print axioms division
#print axioms line_of_remainders
#print axioms balanced_factor
#print axioms prime_example
end ThreeCubesResearch.NodalTorusFactorDescent
