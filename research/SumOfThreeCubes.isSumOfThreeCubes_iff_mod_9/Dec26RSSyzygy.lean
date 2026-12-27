import Dec26RSPellDirection

/-! Two cubic polynomial rows and an integral binary cubic test for the
transfer of a factor between a proposed pair sum and an Eisenstein norm. -/
namespace ThreeCubesResearch.RaySufficiency.Syzygy

variable {R : Type*} [CommRing R]

def X (q z : R) :=
  -q*(q+8)^3-72*q*(q+8)*z^2-96*(q+2)*z^4-64*z^6
def Y (q z : R) :=
  12*q*(q+8)^2*z+16*(q^2+22*q+4)*z^3+192*z^5
def D (q z : R) :=
  64*(1-q-z^2)^3+q*(q+8)^3

theorem normalization (q z : R) :
    64*(z-z^2)^3-8*z^3*q^2+q*(4*z-q-8)^3+
      24*q*z*(z-z^2)*(4*z-q-8) = X q z+Y q z := by
  unfold X Y
  ring

def d₄ (q : R) := q^4+4*q^3+168*q^2-352*q-64
def d₆ (q : R) := q^6+28*q^5-160*q^4+4000*q^3-2560*q^2-20480*q-512

def E₁ (q z : R) :=
  -(q^2-20*q-8)^2*d₄ q+
  48*(q^6-12*q^5+156*q^4-1040*q^3-1248*q^2+8448*q+256)*z^2
def E₂ (q z : R) :=
  -12*(q^7+20*q^6-8*q^5+3216*q^4-5632*q^3+7808*q^2-24064*q-1024)*z-
  8*d₆ q*z^3
def E₃ (q z : R) :=
  -q*(q+8)^3*d₄ q-
  24*q*(q+8)*(3*q^4-20*q^3+312*q^2-576*q-448)*z^2
def O₁ (q z : R) :=
  12*(q^5+10*q^4+152*q^3-736*q^2-2944*q-128)*z+8*d₄ q*z^3
def O₂ (q z : R) :=
  d₆ q-96*(7*q^3+20*q^2+200*q+16)*z^2
def O₃ (q z : R) :=
  -24*q*(q+8)^2*(5*q+4)*z-8*d₄ q*z^3

set_option maxHeartbeats 3000000 in
theorem firstMinor (q z : R) :
    E₂ q z*O₃ q z-E₃ q z*O₂ q z= -d₄ q*d₆ q*X q z := by
  unfold E₂ E₃ O₃ O₂ d₄ d₆ X
  ring

set_option maxHeartbeats 3000000 in
theorem secondMinor (q z : R) :
    E₃ q z*O₁ q z-E₁ q z*O₃ q z= -d₄ q*d₆ q*Y q z := by
  unfold E₃ E₁ O₁ O₃ d₄ d₆ Y
  ring

set_option maxHeartbeats 3000000 in
theorem thirdMinor (q z : R) :
    E₁ q z*O₂ q z-E₂ q z*O₁ q z= -d₄ q*d₆ q*D q z := by
  unfold E₁ E₂ O₂ O₁ d₄ d₆ D
  ring

theorem fiveResidues :
    ∀ q : ZMod 5, d₄ q*d₆ q≠0 := by
  decide

def N (x y : R) := x^2-x*y+y^2
def P (x y a b : R) := x*a-y*b
def Q (x y a b : R) := y*a+(x-y)*b

theorem normProduct (x y a b : R) :
    N (P x y a b) (Q x y a b)=N x y*N a b := by
  unfold N P Q
  ring

theorem fromTransfer {x y a b k d s u v : ℤ} (hk : k≠0)
    (h : k^3=d*N a b) (hc : P x y a b+Q x y a b=s*d)
    (hu : k*u=P x y a b) (hv : k*v=Q x y a b) :
    u^3+v^3=s*N x y := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hk)
  calc
    k^3*(u^3+v^3)=(k*u+k*v)*N (k*u) (k*v) := by unfold N; ring
    _ = s*d*(N x y*N a b) := by rw [hu,hv,hc,normProduct]
    _ = k^3*(s*N x y) := by rw [h]; ring

def re (x y u v : R) := N u v*(u*(x-y)+v*y)
def im (x y u v : R) := N u v*(v*x-u*y)

theorem toTransfer {x y s u v : R} (h : u^3+v^3=s*N x y) :
    (N x y*N u v)^3=(N x y)^2*N (re x y u v) (im x y u v) ∧
    P x y (re x y u v) (im x y u v)+Q x y (re x y u v) (im x y u v)=s*(N x y)^2 ∧
    N x y*N u v*u=P x y (re x y u v) (im x y u v) ∧
    N x y*N u v*v=Q x y (re x y u v) (im x y u v) := by
  unfold re im P Q N at *
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · linear_combination (x^2-x*y+y^2)*h
  · ring
  · ring

#print axioms normalization
#print axioms firstMinor
#print axioms secondMinor
#print axioms thirdMinor
#print axioms fiveResidues
#print axioms normProduct
#print axioms fromTransfer
#print axioms toTransfer

end ThreeCubesResearch.RaySufficiency.Syzygy
