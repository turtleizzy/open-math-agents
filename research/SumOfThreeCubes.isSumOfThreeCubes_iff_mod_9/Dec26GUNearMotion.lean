import Dec26GUNearBound

/-! Two integral operations on the level sets of one ternary quadratic form. -/
namespace ThreeCubesResearch.GUNear

def Q (s D R : ℤ) := 3*D^2-107*s^2+108*s*R-36*R^2
def Y (s R : ℤ) := 107*s-54*R
def E (s D R : ℤ) := D-6*s+3*R
def L (s D R : ℤ) := s+15*E s D R-3*R

def shiftS (s D R t : ℤ) := s+(312*E s D R-18*L s D R)*t+156*L s D R*t^2
def shiftD (s D R t : ℤ) := D+(1560*E s D R-104*L s D R)*t+780*L s D R*t^2
def shiftR (s D R t : ℤ) := R+(104*E s D R-L s D R)*t+52*L s D R*t^2

def pellS (s D R a v : ℤ) := s+a*Y s R+3*v*D
def pellD (s D R a v : ℤ) := v*Y s R+(1+107*a)*D

theorem level (X Z R : ℤ) :
    4*(X^3+Z^3+(R-3*(X+Z))^3)=(X+Z)*Q (X+Z) (X-Z) R+4*R^3 := by
  unfold Q
  ring

theorem norm (s D R : ℤ) : 107*Q s D R=321*D^2-(Y s R)^2-936*R^2 := by
  unfold Q Y
  ring

theorem split (s D R : ℤ) :
    Q s D R=L s D R*(s+21*E s D R+3*R)-312*(E s D R)^2 := by
  unfold L E Q
  ring

theorem shift (s D R t : ℤ) :
    Q (shiftS s D R t) (shiftD s D R t) (shiftR s D R t)=Q s D R := by
  unfold shiftS shiftD shiftR L E Q
  ring

theorem shiftY (s D R t : ℤ) :
    Y (shiftS s D R t) (shiftR s D R t)=
      Y s R+(27768*E s D R-1872*L s D R)*t+13884*L s D R*t^2 := by
  unfold shiftS shiftR Y
  ring

variable {M x y z s D R C a v : ℤ}

theorem pell (unit : (1+107*a)^2-321*v^2=1) (s D R : ℤ) :
    Q (pellS s D R a v) (pellD s D R a v) R=Q s D R := by
  apply mul_left_cancel₀ (by decide : (107:ℤ)≠0)
  rw [norm,norm]
  unfold pellS pellD Y
  linear_combination (321*D^2-(107*s-54*R)^2)*unit

structure Track (M x y z C s D R : ℤ) : Prop where
  form : Q s D R= -C
  sum : 2*M∣s-(x+y)
  diff : 2*M∣D-(x-y)
  last : 2*M∣R-(z+3*(x+y))

namespace Track

theorem advance (h : Track M x y z C s D R) (k : ℤ) :
    Track M x y z C (shiftS s D R (2*M*k)) (shiftD s D R (2*M*k))
      (shiftR s D R (2*M*k)) := by
  obtain ⟨i,hi⟩ := h.sum
  obtain ⟨j,hj⟩ := h.diff
  obtain ⟨l,hl⟩ := h.last
  refine ⟨(shift ..).trans h.form,?_,?_,?_⟩
  · exact ⟨i+(312*E s D R-18*L s D R)*k+312*L s D R*M*k^2,by
      unfold shiftS
      linear_combination hi⟩
  · exact ⟨j+(1560*E s D R-104*L s D R)*k+1560*L s D R*M*k^2,by
      unfold shiftD
      linear_combination hj⟩
  exact ⟨l+(104*E s D R-L s D R)*k+104*L s D R*M*k^2,by
    unfold shiftR
    linear_combination hl⟩

theorem move (h : Track M x y z C s D R) (unit : (1+107*a)^2-321*v^2=1)
    (da : 2*M∣a) (dv : 2*M∣v) :
    Track M x y z C (pellS s D R a v) (pellD s D R a v) R := by
  obtain ⟨i,hi⟩ := h.sum
  obtain ⟨j,hj⟩ := h.diff
  obtain ⟨l,rfl⟩ := da
  obtain ⟨k,rfl⟩ := dv
  refine ⟨(pell unit ..).trans h.form,?_,?_,h.last⟩
  · exact ⟨i+l*Y s R+3*k*D,by unfold pellS;linear_combination hi⟩
  exact ⟨j+k*Y s R+107*l*D,by unfold pellD;linear_combination hj⟩

theorem output (h : Track M x y z C s D R) :
    ∃ X W Z : ℤ, X+W=s ∧ X-W=D ∧ Z=R-3*s ∧ M∣X-x ∧ M∣W-y ∧ M∣Z-z ∧
      4*(X^3+W^3+Z^3)=4*R^3-C*s := by
  obtain ⟨i,hi⟩ := h.sum
  obtain ⟨j,hj⟩ := h.diff
  obtain ⟨k,hk⟩ := h.last
  let X := x+M*(i+j)
  let W := y+M*(i-j)
  have a : X+W=s := by unfold X W;linear_combination -hi
  have b : X-W=D := by unfold X W;linear_combination -hj
  refine ⟨X,W,R-3*s,a,b,rfl,⟨i+j,by unfold X;ring⟩,⟨i-j,by unfold W;ring⟩,
    ⟨2*k-6*i,by linear_combination hk-3*hi⟩,?_⟩
  have e := level X W R
  rw [a,b,h.form] at e
  linear_combination e

#print axioms advance
#print axioms move
#print axioms output
end Track
end ThreeCubesResearch.GUNear
