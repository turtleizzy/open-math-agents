import Dec30CBTurnSeeds

/-! Constructing an ordinary Pell unit from a represented one and a quadratic order of the same discriminant. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

variable {w a b c r t : ℤ}

theorem half (h : r^2+a*r*t+b*c*t^2=1) (i : 2∣a ∨ 2∣b*c) :
    ∃ z : ℤ, 2*r+a*t=2*z := by
  have v : 2∣a*t := by
    rcases i with e|e
    · exact dvd_mul_of_dvd_left e _
    have d : ¬2∣r*(r+a*t) := by
      intro j
      have f := dvd_add j (dvd_mul_of_dvd_left e (t^2))
      rw [show r*(r+a*t)+b*c*t^2=1 by linear_combination h] at f
      omega
    rw [Int.prime_two.dvd_mul] at d
    omega
  exact dvd_add (dvd_mul_right _ _) v

namespace Anchor

theorem ordinary (p : Anchor w) (h : r^2+p.a*r*t+p.b*p.c*t^2=1)
    (i : 2∣p.a ∨ 2∣p.b*p.c) (z : ¬3∣t) (q : CubeMod w (r-p.c*t)) :
    ∃ e : p.Sol, p.Test e := by
  obtain ⟨l,v⟩ := half h i
  have d : p.disc=p.a^2-4*p.b*p.c := rfl
  have j : 4*l^2-p.disc*t^2=4 := by
    linear_combination 4*h-(2*r+p.a*t+2*l)*v-t^2*d
  have k : ¬3 ∣ l := by
    rintro ⟨u,e⟩
    obtain ⟨s,f⟩ := p.ramified.1
    have m : 3 ∣ (4:ℤ) := ⟨4*l*u-s*t^2,by linear_combination -j+4*l*e-t^2*f⟩
    omega
  have e : (2*l^2-1)^2-p.disc*(l*t)^2=1 := by linear_combination l^2*j
  refine ⟨Pell.Solution₁.mk _ _ e,?_,?_⟩
  · rw [Pell.Solution₁.y_mk,Int.prime_three.dvd_mul]
    exact not_or.mpr ⟨k,z⟩
  apply q.square.change
  unfold scalar
  rw [Pell.Solution₁.x_mk,Pell.Solution₁.y_mk]
  refine Int.modEq_of_dvd ⟨3*t*(l-p.c*t),?_⟩
  linear_combination h-(l+r-p.c*t)*v+t*(l-p.c*t)*p.row.level

end Anchor

def form (P Q G x y : ℤ) := P*Q*x^2-Q*G*x*y+P^2*y^2
def re (P Q G x y : ℤ) := Q^2*G*x^3-3*P^2*Q*x^2*y+P^3*y^3
def im (P Q G x y : ℤ) := -Q*x^3+3*P*x*y^2-G*y^3

theorem norm_cube (P Q G x y : ℤ) :
    re P Q G x y^2+Q*G*re P Q G x y*im P Q G x y+Q*P^3*im P Q G x y^2 =
    form P Q G x y^3 := by
  unfold re im form
  ring

theorem compare (P Q G x y c : ℤ) :
    -Q*c*(re P Q G x y-c*im P Q G x y)-(P*Q*x+c*y)^3 =
    -(c*y^3+Q^2*x^3)*(c^2+c*(Q*G)+Q*P^3) := by
  unfold re im
  ring

theorem nz_three {P Q G x y : ℤ}
    (p : (P:ZMod 3)=2) (q : (Q:ZMod 3)=2) (g : (G:ZMod 3)=2)
    (e : form P Q G x y=1) : ¬3∣im P Q G x y := by
  intro j
  have t := congrArg (Int.cast (R:=ZMod 3)) e
  have i : ((im P Q G x y:ℤ):ZMod 3)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr j
  unfold form at t
  unfold im at i
  push_cast at t i
  rw [p,q,g] at t i
  have k : ∀ a b : ZMod 3,
      2*2*a^2-2*2*a*b+2^2*b^2=1 → -2*a^3+3*2*a*b^2-2*b^3≠0 := by decide
  exact k x y t i

#print axioms Anchor.ordinary
#print axioms norm_cube
#print axioms nz_three

end Turn

end ThreeCubesResearch.Bridge
