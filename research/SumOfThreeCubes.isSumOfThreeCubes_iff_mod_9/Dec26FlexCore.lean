import Dec26DivideTest

/-! A quartic for varying the elliptic curve at fixed level. -/
namespace ThreeCubesResearch.Flex

def quartic (i j v : ℤ) := v^4-6*i*v^2+j*v-3*i^2

def curve (i j x : ℤ) := 4*x^3-12*i*x+j

theorem difference (i j v w : ℤ) :
    w*quartic i j v - v*quartic i j w =
      (v-w)*(v*w*(v-w)^2+3*(i-v*w)^2) := by
  unfold quartic
  ring

theorem unique {i j v w : ℤ} (hv : 0<v) (hw : 0<w)
    (ev : quartic i j v=0) (ew : quartic i j w=0) : v=w := by
  by_contra h
  have e := difference i j v w
  rw [ev,ew,mul_zero,mul_zero,sub_zero] at e
  have hp : 0 < v*w*(v-w)^2+3*(i-v*w)^2 := by
    have ht := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    positivity
  exact (mul_ne_zero (sub_ne_zero.mpr h) hp.ne') e.symm

theorem discriminant {i j v : ℤ} (he : quartic i j v=0) :
    v^2*(j^2-64*i^3)=(v^2-i)^3*(v^2-9*i) := by
  unfold quartic at he
  linear_combination (j*v-v^4+6*i*v^2+3*i^2)*he

theorem flex (q b x : ℤ) :
    curve (q*(b-q^3)) (3*b^2-4*q^6) x =
      4*(x-q^2)^3+3*(2*q*x-b)^2 := by
  unfold curve
  ring

theorem root (q b : ℤ) : quartic (q*(b-q^3)) (3*b^2-4*q^6) (q^2)=0 := by
  unfold quartic
  ring

theorem shifted (i j v l : ℤ) :
    quartic i j v = v*(curve i j l - 4*(l-v)^3)-3*(i+v^2-2*l*v)^2 := by
  unfold quartic curve
  ring

def c (n s : ℤ) := s^3*(4*n-s^3)

def inv (l s a : ℤ) := l^2-s^2*a

def coeff (n s l i : ℤ) := c n s-4*l^3+12*l*i

theorem chart (n s l a z : ℤ) :
    quartic (inv l s a) (coeff n s l (inv l s a)) (l-s*z) =
      s^3*((l-s*z)*(4*(n-z^3)-s^3)-3*s*(z^2-a)^2) := by
  rw [shifted _ _ _ l]
  unfold curve coeff c inv
  ring

theorem from_triple {n s x y z : ℤ} (hs : s=x+y) (e : n=x^3+y^3+z^3) (q : ℤ) :
    let l := q^2+s*z
    let i := inv l s (z^2-q*(x-y))
    quartic i (coeff n s l i) (q^2)=0 := by
  dsimp
  rw [e,hs]
  unfold quartic coeff inv c
  ring

#print axioms unique
#print axioms discriminant
#print axioms flex
#print axioms chart
#print axioms from_triple

end ThreeCubesResearch.Flex
