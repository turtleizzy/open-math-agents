import Dec27IDAffine

/-! Explicit polynomial coefficients for the three-coordinate affine transfer. -/
namespace ThreeCubesResearch.ID.Affine

def B (t : ℤ) := 288*t^2+552*t+329
def X (t : ℤ) := 17*B t-2064
def Y (t : ℤ) := 7*B t+129
def Z (t : ℤ) := 129*(24*t+23)

def A (t : ℤ) := 2*X t
def C (t : ℤ) := Y t+Z t
def E (t : ℤ) := Y t-Z t

def tail (t : ℤ) := 925655040*t^5 + 5322516480*t^4 + 12338583552*t^3 +
  14709810816*t^2 + 9576886824*t + 3308235498

def K (t : ℤ) := 493042873+t*tail t

def H (t : ℤ) := 140341248*t^6+806962176*t^5+1510036992*t^4+
  847699776*t^3-534108060*t^2-765718047*t-234230965

theorem family (t : ℤ) : Jet (129*K t) (129*B t^3)
    (A t) (C t) (E t) (B t) (4*B t) (4*B t) := by
  constructor <;> simp only [A,C,E,X,Y,Z,B,K,tail] <;> ring

theorem link (t : ℤ) : K t-2*H t=27*B t^3 := by
  unfold K H B tail
  ring

theorem odd (t : ℤ) : K t%6=1 ∧ C t%2=1 ∧ E t%2=1 := by
  unfold K tail C E Y Z B
  ring_nf
  omega

theorem growth (t : ℤ) (ht : 0≤t) : t<K t := by
  have h : 0<tail t := by unfold tail; positivity
  have := le_mul_of_one_le_right ht (show 1≤tail t by omega)
  unfold K
  omega

theorem side (t : ℤ) : 7*X t-17*Y t= -16641 := by
  unfold X Y
  ring

theorem relation (t : ℤ) : 139534785+K t*2 =
    B t*(6428160*t^4+24641280*t^3+31112208*t^2+14370492*t+3421339) := by
  unfold K tail B
  ring

#print axioms family
#print axioms link
#print axioms odd
#print axioms growth
#print axioms relation

end ThreeCubesResearch.ID.Affine
