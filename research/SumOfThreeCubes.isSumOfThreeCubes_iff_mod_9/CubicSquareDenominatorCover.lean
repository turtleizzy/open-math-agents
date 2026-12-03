import Mathlib.Tactic

namespace ThreeCubesResearch.CubicSquareDenominatorCover

variable {R : Type*} [CommRing R]

def cubic (b c d x y : R) : R := x^3+b*x^2*y+c*x*y^2+d*y^3

def quarticX (b c d x y : R) : R :=
  x^4-2*c*x^2*y^2-8*d*x*y^3+(c^2-4*b*d)*y^4

def quarticY (b c d x y : R) : R := 4*y*cubic b c d x y

def sextic (b c d x y : R) : R :=
  x^6+2*b*x^5*y+5*c*x^4*y^2+20*d*x^3*y^3
    +5*(4*b*d-c^2)*x^2*y^4+(8*b^2*d-2*b*c^2-4*c*d)*x*y^5
    +(4*b*c*d-c^3-8*d^2)*y^6

def sexticDx (b c d x : R) : R :=
  6*x^5+10*b*x^4+20*c*x^3+60*d*x^2+10*(4*b*d-c^2)*x
    +(8*b^2*d-2*b*c^2-4*c*d)

def cubicDx (b c x : R) : R := 3*x^2+2*b*x+c

theorem square_pullback (b c d x y : R) :
    cubic b c d (quarticX b c d x y) (quarticY b c d x y)=(sextic b c d x y)^2 := by
  unfold cubic quarticX quarticY sextic cubic
  ring

theorem nonmonic_pullback (a b c d x y : R) :
    let U := quarticX b (a*c) (a^2*d) x y
    let V := quarticY b (a*c) (a^2*d) x y
    a*U^3+b*U^2*(a*V)+c*U*(a*V)^2+d*(a*V)^3=a*(sextic b (a*c) (a^2*d) x y)^2 := by
  dsimp only
  rw [← square_pullback]
  unfold cubic
  ring

theorem derivative_identity (b c d x : R) :
    let U := quarticX b c d x 1
    let V := quarticY b c d x 1
    2*V*sexticDx b c d x - 12*cubicDx b c x*sextic b c d x 1 =
      4*(3*U^2+2*b*U*V+c*V^2) := by
  dsimp [quarticX,quarticY,cubic,sexticDx,cubicDx,sextic]
  ring

theorem numerator_at_cubic_root (b c d x : R) (h : cubic b c d x 1=0) :
    quarticX b c d x 1=(cubicDx b c x)^2 := by
  unfold quarticX cubicDx
  unfold cubic at h
  linear_combination -(8*x+4*b)*h

theorem endpoints (b c d x : R) :
    quarticX b c d x 0=x^4 ∧ quarticY b c d x 0=0 ∧ sextic b c d x 0=x^6 := by
  simp [quarticX,quarticY,sextic]

/-- At a simple prime of the leading coefficient, the quartic formula has
a fixed common square when the first input coordinate also vanishes. -/
def normalizedX (p e b c d z y : R) : R :=
  p^2*z^4-2*p*e*c*z^2*y^2-8*p*e^2*d*z*y^3+e^2*(c^2-4*b*d)*y^4

def normalizedY (p e b c d z y : R) : R :=
  4*p*e*y*(p*z^3+b*z^2*y+e*c*z*y^2+e^2*d*y^3)

def normalizedG (p e b c d z y : R) : R :=
  p^3*z^6+2*b*p^2*z^5*y+5*p^2*e*c*z^4*y^2+20*p^2*e^2*d*z^3*y^3
    -5*p*e^2*(c^2-4*b*d)*z^2*y^4
    +(-2*b*e^2*(c^2-4*b*d)-4*p*e^3*c*d)*z*y^5
    +(-e^3*c*(c^2-4*b*d)-8*p*e^4*d^2)*y^6

theorem local_scalings (p e b c d z y : R) :
    let a := p*e
    quarticX b (a*c) (a^2*d) (p*z) y = p^2*normalizedX p e b c d z y ∧
    a*quarticY b (a*c) (a^2*d) (p*z) y = p^2*normalizedY p e b c d z y ∧
    sextic b (a*c) (a^2*d) (p*z) y = p^3*normalizedG p e b c d z y := by
  dsimp [quarticX,quarticY,cubic,sextic,normalizedX,normalizedY,normalizedG]
  exact ⟨by ring,by ring,by ring⟩

theorem local_residues (b c d e z y x : R) :
    normalizedX 0 e b c d z y=e^2*(c^2-4*b*d)*y^4 ∧
    normalizedY 0 e b c d z y=0 ∧
    quarticX b 0 0 x y=x^4 ∧ sextic b 0 0 x y=x^5*(x+2*b*y) ∧
    sexticDx b 0 0 (-2*b)=(-2*b)^5 := by
  dsimp [normalizedX,normalizedY,quarticX,sextic,sexticDx]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

section
variable {K : Type*} [Field K] [CharZero K]

theorem no_multiple_root (b c d : K)
    (smooth : ∀ x : K, cubic b c d x 1=0 → cubicDx b c x ≠0)
    (x : K) (hg : sextic b c d x 1=0) : sexticDx b c d x≠0 := by
  intro hder
  let U := quarticX b c d x 1
  let V := quarticY b c d x 1
  have hF : cubic b c d U V=0 := by simpa [U,V,hg] using square_pullback b c d x 1
  have hV : V≠0 := by
    intro hv
    have hx : cubic b c d x 1=0 := by
      dsimp [V,quarticY] at hv
      simpa using hv
    have hu : U ≠ 0 := by
      dsimp [U]
      rw [numerator_at_cubic_root b c d x hx]
      exact pow_ne_zero _ (smooth x hx)
    simp [cubic,hv,hu] at hF
  have hroot : cubic b c d (U/V) 1=0 := by
    unfold cubic at hF ⊢
    field_simp [hV]
    linear_combination hF
  apply smooth (U/V) hroot
  have he := derivative_identity b c d x
  change 2*V*_ - 12*_ * _=4*(3*U^2+2*b*U*V+c*V^2) at he
  rw [hg,hder] at he
  unfold cubicDx
  field_simp [hV]
  linear_combination -(1/4:K)*he
end

theorem example_fifty_seven :
    let D : ℤ := 173*(49103*5999563)^2
    let X : ℤ := 251495135530547268380380613
    let Y : ℤ := -255951866722029212546315746
    let Z : ℤ := 101757509177601570599719472
    X^3+Y^3+Z^3=57*D^3 ∧ Int.gcd X D=1 ∧ Int.gcd Y D=1 ∧ Int.gcd Z D=1 ∧
      Nat.Prime 173 ∧ Nat.Prime 49103 ∧ Nat.Prime 5999563 := by
  norm_num [Int.gcd]

end ThreeCubesResearch.CubicSquareDenominatorCover
