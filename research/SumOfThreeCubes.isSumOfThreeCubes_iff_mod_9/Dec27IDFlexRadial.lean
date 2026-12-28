import Dec27IDFlexThree
import RadialPlaneComposition

/-! A radial plane containing both a pole and an integral mark at three. -/
namespace ThreeCubesResearch.ID.FlexThree

open ThreeCubesResearch.RadialPlaneComposition

theorem mixed_columns {i j : ℤ} (hi : ¬3∣i) (hj : ¬3∣j)
    (a b c d e f : ℤ) :
    let u := j+3*a
    let v := j+3*b
    let w := j+3*c
    let x := i+3*d
    let y := -i+3*e
    let z := 3*f
    (3∣u^2*x+v^2*y+w^2*z) ∧ ¬3∣u*x^2+v*y^2+w*z^2 := by
  dsimp
  constructor
  · refine ⟨a*(2*j+3*a)*i-b*(2*j+3*b)*i+
        (j+3*a)^2*d+(j+3*b)^2*e+(j+3*c)^2*f,?_⟩
    ring
  · intro h
    have hh : 3∣(j+3*a)*(i+3*d)^2+(j+3*b)*(-i+3*e)^2+(j+3*c)*(3*f)^2-
        2*j*i^2 := by
      refine ⟨a*(i+3*d)^2+b*(-i+3*e)^2+
           j*(d*(2*i+3*d)+e*(-2*i+3*e))+3*(j+3*c)*f^2,?_⟩
      ring
    have hv : 3∣2*j*i^2 := by omega
    rcases Int.prime_three.dvd_or_dvd hv with h1|h2
    · rcases Int.prime_three.dvd_or_dvd h1 with h3|h4
      · omega
      · exact hj h4
    · exact hi (Int.prime_three.dvd_of_dvd_pow h2)

theorem mixed_reduction {a b c d : ℤ} (ha : 3∣a) (ha' : ¬9∣a)
    (hb : 3∣b) (hc : ¬3∣c) (hd : 3∣d) :
    let f : Form ℤ := ⟨a,b,c,d⟩
    (3∣f.disc ∧ ¬9∣f.disc) ∧
    (27∣2*f.ordinate 1 0+(a*d-b*c)*a) ∧
    (¬3∣2*f.ordinate 0 1+(a*d-b*c)*d) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hd
  have hm : ¬3∣u*c^3 := by
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h1|h2
    · omega
    · exact hc (Int.prime_three.dvd_of_dvd_pow h2)
  have hv : 9∣(3*u)^2*(3*w)^2-6*(3*u)*(3*v)*c*(3*w)-3*(3*v)^2*c^2+
        4*(3*u)*c^3+4*(3*v)^3*(3*w) -12*(u*c^3) :=
    ⟨9*u^2*w^2-18*u*v*c*w-3*v^2*c^2+36*v^3*w,by ring⟩
  dsimp [Form.disc,Form.ordinate]
  refine ⟨by omega,⟨-u^2*w+u*v*c-2*v^3,by ring⟩,?_⟩
  intro he
  apply hc
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  have h' : 3∣2*((-(3*u)^2*(3*w)+2*(3*u)*(3*v)*c-(3*v)^3)*0^3+
      3*(3*u)*(c^2-(3*v)*(3*w))*0^2*1+3*(3*v)*(c^2-(3*v)*(3*w))*0*1^2+
      c*(c^2-(3*v)*(3*w))*1^3)+(3*u*(3*w)-3*v*c)*(3*w)-2*c^3 :=
    ⟨9*u*w^2-9*v*c*w,by ring⟩
  omega

#print axioms mixed_columns
#print axioms mixed_reduction
end ThreeCubesResearch.ID.FlexThree
