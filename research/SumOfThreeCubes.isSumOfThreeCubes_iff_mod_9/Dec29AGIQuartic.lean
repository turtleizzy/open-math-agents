import Mathlib.Algebra.Prime.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Local arithmetic at the critical disk of a quartic rational section. -/
namespace ThreeCubesResearch.AGI.Quartic
variable {R : Type*} [CommRing R]

theorem total (x y z : R) :
    (x+y+z)^3 + 3*(x+y)*(x+z)*(-y-z) = x^3+y^3+z^3 := by ring

theorem face4 (s a w : R) :
    4*w^3-12*w^2*s+12*w*s^2-3*s^3+12*s*a^2 =
    s^3+3*s*(2*a)^2+4*(w-s)^3 := by ring

def N (t x y z : R) := x^3+t*y^3+t^2*z^3-3*t*x*y*z

theorem norm_prod (t a b c d e f : R) :
    N t (a*d+t*(b*f+c*e)) (a*e+b*d+t*c*f) (a*f+b*e+c*d)
      = N t a b c * N t d e f := by
  unfold N
  ring

def L (t x : R) := 1+3*t*x
def G (g r x : R) := g+r*x

def Np (u t g r b p m x : R) :=
  N (3*u*L t x) (G g r x) (G b p x) m

def Nm (u t g r b p m x : R) :=
  G g r x ^ 3 + 9*u*L t x*G b p x ^ 3 + 3*u^2*L t x^2*m^3
    - 9*u*L t x * G g r x * G b p x * m

theorem Nm_scaled (u t g r b p m x : R) :
    Nm u t g r b p (3*m) x = N (9*u*L t x) (G g r x) (G b p x) m := by
  unfold Nm N
  ring

def Wp (u t a g r h q b d p m n x : R) :=
  -3*u*L t x * (G g r x*n + G h q x*m + G b p x*G d p x
    - a*(G g r x*G d p x+G h q x*G b p x+3*u*L t x*m*n))

def Wm (u t a g r h q b d p m n x : R) :=
  3*u*L t x * (G g r x*G d p x + G h q x*G b p x+u*L t x*m*n
    - a*(G g r x*G h q x+3*u*L t x*(G b p x*n+G d p x*m)))

def diff (f : R → R) := f 1+f (-1)-2*f 0

theorem Np_diff (u t g r b p m : R) :
    (9:R) ∣ diff (Np u t g r b p m) - 6*g*r^2 := by
  refine ⟨2*(3*b^2*p*t*u-3*b*m*r*t*u+b*p^2*u-3*g*m*p*t*u+9*m^3*t^2*u^2-
    m*p*r*u+p^3*t*u), ?_⟩
  unfold diff Np N L G
  ring

theorem Nm_diff (u t g r b p m : R) :
    (9:R) ∣ diff (Nm u t g r b p m) - 6*g*r^2 := by
  refine ⟨2*(9*b^2*p*t*u-3*b*m*r*t*u+3*b*p^2*u-3*g*m*p*t*u+3*m^3*t^2*u^2-
    m*p*r*u+3*p^3*t*u), ?_⟩
  unfold diff Nm L G
  ring

theorem Wp_diff (u t a g r h q b d p m n : R)
    (hq : (3:R) ∣ q-r) (hp : (3:R) ∣ 2*p-a*r) :
    (9:R) ∣ diff (Wp u t a g r h q b d p m n) := by
  obtain ⟨j,hj⟩ := hq
  obtain ⟨k,hk⟩ := hp
  refine ⟨2*(a*b*q*t*u+a*d*r*t*u+a*g*p*t*u+a*h*p*t*u+9*a*m*n*t^2*u^2-
    b*p*t*u-d*p*t*u-m*q*t*u-n*r*t*u-u*p*(-p+2*k-a*j)), ?_⟩
  unfold diff Wp L G
  linear_combination 6*u*p*a*hj - 12*u*p*hk

theorem Wm_diff (u t a g r h q b d p m n : R)
    (hq : (3:R) ∣ q-r) (hp : p=a*(r+q)) :
    (9:R) ∣ diff (Wm u t a g r h q b d p m n) := by
  obtain ⟨j,hj⟩ := hq
  refine ⟨2*(-9*a*b*n*t^2*u^2-9*a*d*m*t^2*u^2-a*g*q*t*u-a*h*r*t*u-
    6*a*m*p*t*u^2-6*a*n*p*t*u^2+b*q*t*u+d*r*t*u+g*p*t*u+h*p*t*u+
    3*m*n*t^2*u^2+u*a*(r^2+3*r*j+3*j^2)), ?_⟩
  unfold diff Wm L G
  rw [hp,show q=r+3*j by linear_combination hj]
  ring

variable [IsDomain R]

theorem conflict (h3 : Prime (3:R)) {F H W : R → R} {g r h q : R}
    (hF : (9:R) ∣ diff F - 6*g*r^2) (hH : (9:R) ∣ diff H - 6*h*q^2)
    (hW : (9:R) ∣ diff W)
    (he : (9:R) ∣ diff F - diff H - 2*diff W)
    (hq : (3:R) ∣ q-r) (hr : ¬ (3:R) ∣ r) (hg : ¬ (3:R) ∣ g-h) : False := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hH
  obtain ⟨c,hc⟩ := hW
  obtain ⟨d,hd⟩ := he
  obtain ⟨j,hj⟩ := hq
  have hp : (3:R) ∣ 2*(g-h)*r^2 := by
    refine ⟨d-a+b+2*c+2*h*j*(q+r), ?_⟩
    apply mul_left_cancel₀ h3.ne_zero
    linear_combination hd - ha + hb + 2*hc + 6*h*(q+r)*hj
  have ht : ¬ (3:R) ∣ 2 := by
    intro h2
    apply h3.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1:R)=3-2 by ring]
    obtain ⟨k,hk⟩ := h2
    exact ⟨1-k,by linear_combination -hk⟩
  rcases h3.dvd_or_dvd hp with v|v
  · exact (h3.dvd_or_dvd v).elim ht hg
  exact hr (h3.dvd_of_dvd_pow v)

/-- The positive valuation orientation. -/
theorem forward (h3 : Prime (3:R)) (u t a g r h q b d p m n : R)
    (hq : (3:R) ∣ q-r) (hp : (3:R) ∣ 2*p-a*r)
    (hr : ¬ (3:R) ∣ r) (hg : ¬ (3:R) ∣ g-h)
    (he : (9:R) ∣ diff (Np u t g r b p m) - diff (Np u t h q d p n) -
      2*diff (Wp u t a g r h q b d p m n)) : False :=
  conflict h3 (Np_diff ..) (Np_diff ..) (Wp_diff _ _ _ _ _ _ _ _ _ _ _ _ hq hp) he hq hr hg

/-- The reciprocal orientation. -/
theorem reverse (h3 : Prime (3:R)) (u t a g r h q b d p m n : R)
    (hq : (3:R) ∣ q-r) (hp : p=a*(r+q))
    (hr : ¬ (3:R) ∣ r) (hg : ¬ (3:R) ∣ g-h)
    (he : (9:R) ∣ diff (Nm u t g r b p m) - diff (Nm u t h q d p n) -
      2*diff (Wm u t a g r h q b d p m n)) : False :=
  conflict h3 (Nm_diff ..) (Nm_diff ..) (Wm_diff _ _ _ _ _ _ _ _ _ _ _ _ hq hp) he hq hr hg

#print axioms total
#print axioms face4
#print axioms norm_prod
#print axioms Nm_scaled
#print axioms Np_diff
#print axioms Nm_diff
#print axioms Wp_diff
#print axioms Wm_diff
#print axioms conflict
#print axioms forward
#print axioms reverse
end ThreeCubesResearch.AGI.Quartic
