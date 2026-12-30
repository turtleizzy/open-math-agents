import Dec30IXTorus

/-! The quadratic trace and discriminant at a zero of n-u³ in normalized Pell coordinates. -/
namespace ThreeCubesResearch.IX.Root

variable {R : Type*} [CommRing R]

def P (X : R) := 4*X^4+X^2+1
def Q (X : R) := X^4+X^2+1
def A (t d : R) := -(3*t-d)*(d+3)
def C (t d : R) := (3*t+d)*(d-3)

theorem factors {t d : R} (hd : d^2 = 3*(4*t^2-1)) :
    (3*t-d)*(3*t+d) = 3*(1-t^2) ∧
    (d-3)*(d+3) = 12*(t^2-1) := by
  constructor
  · linear_combination -hd
  · linear_combination hd

theorem move {t d g : R} (hd : d^2 = 3*(4*t^2-1)) (hg : g*(d+3)=2*(3*t+d)) :
    A t d*g=6*(t^2-1) ∧ 2*C t d=12*g*(t^2-1) := by
  unfold A C
  constructor
  · linear_combination -(3*t-d)*hg + 2*hd
  · linear_combination -(d-3)*hg + g*hd

theorem normalized {n c d t g : R} (hn : n*t=c^3) (hd : d^2=3*(4*t^2-1))
    (hg : g*(d+3)=2*(3*t+d)) :
    3*Torus.A n c (n*d)*g = 6*c^3*(n*d)*(c^6-n^2) ∧
    6*Torus.C n c (n*d) = 12*c^3*(n*d)*(c^6-n^2)*g := by
  have he : 3*Torus.A n c (n*d) = c^3*n^3*d*A t d ∧
       3*Torus.C n c (n*d) = c^3*n^3*d*C t d := by
    unfold Torus.A Torus.C Torus.K A C
    rw [show c^6=(c^3)^2 by ring,←hn]
    constructor
    · linear_combination t*n^4*(3*t-d)*hd
    · linear_combination -t*n^4*(3*t+d)*hd
  obtain ⟨ha,hc⟩ := move hd hg
  constructor
  · rw [he.1,mul_assoc _ (A t d),ha, show c^6=(c^3)^2 by ring,←hn]
    ring
  · rw [show 6*Torus.C n c (n*d) = 2*(3*Torus.C n c (n*d)) by ring, he.2,
        mul_left_comm, hc, show c^6=(c^3)^2 by ring,←hn]
    ring

theorem factorQ (X : R) :
    (X^2-1)*Q X = (X^3)^2-1 ∧ P X=Q X+3*X^4 := by
  unfold P Q
  constructor <;> ring

variable [IsDomain R]

theorem trace {t X z w : R} (hX : X^3=t) (hx : X^2≠1)
    (he : 4*t^2-1 = X*((t^2-1)*(z+w)+3*t)) :
    X*Q X*(z+w)=P X := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  unfold Q P
  rw [←hX] at he
  linear_combination -he

omit [IsDomain R] in
theorem discriminant {t X z w : R} (hX : X^3=t) (hw : z*w=1)
    (he : X*Q X*(z+w)=P X) :
    (X*Q X*(z-w))^2=(X^2-1)^2*(1-4*t^2) := by
  rw [← hX]
  have h : (X*Q X*(z-w))^2=(X*Q X*(z+w))^2-4*(X*Q X)^2 := by
    linear_combination -4*(X*Q X)^2*hw
  rw [h,he]
  unfold P Q
  ring

#print axioms factors
#print axioms move
#print axioms normalized
#print axioms factorQ
#print axioms trace
#print axioms discriminant

end ThreeCubesResearch.IX.Root
