import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A variable family of cubic forms on a binary cubic with split Hessian. -/
namespace ThreeCubesResearch.BinaryFamily

variable {α : Type*} [CommRing α]

def left (V R T : α) := V*T-R^2
def mid (V R T W : α) := V*W-R*T
def right (R T W : α) := R*W-T^2
def disc (V R T W : α) := mid V R T W^2-4*left V R T*right R T W

def form (V R T W G H : α) :=
  V*H^3-3*R*G*H^2+3*T*H*G^2-W*G^3

def jac (V R T W G H : α) :=
  (V*H^2-2*R*H*G+T*G^2)*(mid V R T W*H-2*right R T W*G)
  -(R*H^2-2*T*H*G+W*G^2)*(2*left V R T*H-mid V R T W*G)

def first (V R T W t : α) :=
  (32*t^3-16)*V+72*t^2*R+3*t*(t^3+16)*T+4*(t^3+4)*W

def second (V R T W t : α) :=
  16*t*(t^3+4)*V+48*(t^3+1)*R+72*t^2*T+t*(32-t^3)*W

def coefX (t : α) := 18*t*(t^3-8)
def coefY (t : α) := 36*(t^3-2)

def pairNumerator (V R T W L t : α) :=
  -(4*V-W)*second V R T W t-coefX t*(mid V R T W+L)-2*coefY t*right R T W

def lastNumerator (V R T W L t : α) :=
  (4*V-W)*first V R T W t+2*coefX t*left V R T+coefY t*(mid V R T W-L)

def root (V R T W L t : α) :=
  (64*(27*L*V - 54*R^3 + 27*R*T*V + 54*R*T*W - 27*T^3 - 16*V^3 + 3*V^2*W - 12*V*W^2
    - 2*W^3))
  +t^1*(288*(9*L*T - 24*R^2*V + 24*R^2*W - 9*R*T^2 - 8*T*V^2 + T*V*W
    - 2*T*W^2))
  +t^2*(720*(9*L*R + 9*R^2*T - 16*R*V^2 + 5*R*V*W + 2*R*W^2 - 6*T^2*V
    - 3*T^2*W))
  +t^3*(40*(108*L*V + 27*L*W + 216*R^3 - 108*R*T*V + 27*R*T*W - 54*T^3 - 128*V^3 - 12*V^2*W
    + 3*V*W^2 + 2*W^3))
  +t^4*(180*(9*L*T + 48*R^2*V + 6*R^2*W - 9*R*T^2 - 32*T*V^2 - 5*T*V*W
    + T*W^2))
  +t^5*(36*(18*L*R + 18*R^2*T + 64*R*V^2 - 2*R*V*W + R*W^2 - 48*T^2*V
    + 3*T^2*W))
  +t^6*(27*L*W + 432*R^3 - 864*R*T*V - 27*R*T*W + 54*T^3 + 512*V^3 + 192*V^2*W - 3*V*W^2
    + W^3)

private def remainder (V R T W L t : α) :=
  -243*(24*L*t^12 + 192*L*t^9 - 3072*L*t^3 - 6144*L + 576*R^2*t^10 - 62208*R^2*t^7
    - 89856*R^2*t^4 - 73728*R^2*t - 72*R*T*t^12 - 4608*R*T*t^9 - 127872*R*T*t^6
    - 73728*R*T*t^3 - 18432*R*T + 768*R*V*t^11 - 52992*R*V*t^8 - 129024*R*V*t^5
    - 116736*R*V*t^2 - 48*R*W*t^11 - 4896*R*W*t^8 - 57600*R*W*t^5 - 30720*R*W*t^2
    - 288*T^2*t^11 - 5616*T^2*t^8 - 62208*T^2*t^5 + 9216*T^2*t^2 - 1920*T*V*t^10
    - 57600*T*V*t^7 - 78336*T*V*t^4 - 12288*T*V*t - 456*T*W*t^10 - 8064*T*W*t^7
    - 52992*T*W*t^4 + 12288*T*W*t + 256*V^2*t^12 - 11264*V^2*t^9 - 39936*V^2*t^6
    - 45056*V^2*t^3 + 4096*V^2 - 8*V*W*t^12 - 2432*V*W*t^9 - 29568*V*W*t^6 - 38912*V*W*t^3
    - 2048*V*W + W^2*t^12 - 176*W^2*t^9 - 2496*W^2*t^6 - 11264*W^2*t^3
    + 4096*W^2)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem identity (V R T W L t : α) (hd : L^2=disc V R T W) :
    let G := first V R T W t
    let H := second V R T W t
    pairNumerator V R T W L t^3+4*lastNumerator V R T W L t^3+root V R T W L t^2 =
      54*(jac V R T W G H-L*form V R T W G H) := by
  dsimp only
  unfold pairNumerator lastNumerator root first second coefX coefY jac form
  unfold disc at hd
  unfold mid left right at hd ⊢
  have h := congrArg (remainder V R T W L t * ·) hd
  unfold remainder at h
  linear_combination h

#print axioms identity

end ThreeCubesResearch.BinaryFamily
