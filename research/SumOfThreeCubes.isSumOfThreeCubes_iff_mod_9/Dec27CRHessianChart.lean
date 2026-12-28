import Dec27CRHessian

/-! An integral two-parameter family in the Hessian criterion, for n=3m. -/
namespace ThreeCubesResearch.CRHessian.Chart

section Formulas
variable {R : Type*} [CommRing R] (f r : R)
def base : R := f^2+9*f+12
def c : R := 1+3*(f-2)*r+3*(f^2+3)*r^2
def k : R := (f+(f^2+3)*r)*(1+(2*f-3)*r+(f^2+3)*r^2)
def w : R := 1+3*(f-1)*r+2*(f^2+3)*r^2
def p : R := c f r+2*(1-3*r)+k f r
def q : R := 2*c f r+3-k f r+(1-3*r)
def g : R := c f r*q f r+(1+k f r)*p f r
end Formulas

def H (r : ℤ) := 1-3*r
def T (m b r : ℤ) := b*(1+m*b^3*r)
def U (b r : ℤ) := -b^2*r

variable (m b r : ℤ)

theorem c_eq :
    C (3*m) (H r) (T m b r) (U b r)=c (m*b^3) r := by
  unfold C H T U c
  push_cast
  ring

theorem k_eq :
    j (3*m) (H r) (T m b r) (U b r)=k (m*b^3) r := by
  unfold j M H T U k
  push_cast
  ring

theorem w_eq :
    W (3*m) (H r) (T m b r) (U b r)=((b*w (m*b^3) r:ℤ):ℚ)^2 := by
  rw [square_form,k_eq]
  unfold B H T U k w
  push_cast
  ring

theorem g_eq :
    G (H r) (C (3*m) (H r) (T m b r) (U b r))
      (j (3*m) (H r) (T m b r) (U b r))=g (m*b^3) r := by
  rw [c_eq,k_eq]
  unfold G P Q g p q H
  push_cast
  ring

theorem cop {f r : ℤ} (h : base f ∣ r) :
    IsCoprime (c f r) (1+k f r) := by
  let a := 2*f*(f+3)
  let e := f+4
  let s := 2*f+r*(f^2+3)-1
  let t := 3*(f-2)*a+3*(f^2+3)*(a*r-e)
  have l : 3*(1+k f r)=s*c f r+(e+a*r) := by unfold s e a c k;ring
  have q : a^2*c f r=(base f)^2+t*(e+a*r) := by unfold t c base a e;ring
  have dx : base f ∣ c f r-1 := by
    obtain ⟨u,eu⟩ := h
    exact ⟨3*(f-2)*u+3*(f^2+3)*r*u,by
      unfold c
      linear_combination (3*(f-2)+3*(f^2+3)*r)*eu⟩
  obtain ⟨x,y,ey⟩ : IsCoprime (c f r) ((base f)^2) := by
    apply IsCoprime.pow_right
    obtain ⟨i,ei⟩ := dx
    exact ⟨1,-i,by linear_combination ei⟩
  exact ⟨x+y*(a^2+t*s),-3*y*t,by linear_combination ey+y*q-y*t*l⟩

#print axioms c_eq
#print axioms k_eq
#print axioms w_eq
#print axioms g_eq
#print axioms cop
end ThreeCubesResearch.CRHessian.Chart
