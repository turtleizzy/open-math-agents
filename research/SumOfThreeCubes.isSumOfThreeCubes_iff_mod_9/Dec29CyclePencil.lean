import Dec29CyclePrimitive

/-! A determinant pencil encoding two tests, and a bound for common divisors of all minors. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable (n : ℤ) (X Y Z : Vec ℤ)

def shift (n t : ℤ) (X Y : Vec ℤ) :=
  (⟨n*X.t+t*Y.r,X.r+t*Y.s,X.s+t*Y.t⟩ : Vec ℤ)

def pencil (n t : ℤ) (X Y Z : Vec ℤ) :=
  det (shift n t X Y) (shift n t Y Z) (shift n t Z X)

theorem pencil_identity (t : ℤ) :
    pencil n t X Y Z=det X Y Z*(n+t^3)+t*(cycle n X Y Z).s+t^2*(cycle n X Z Y).t := by
  simp only [pencil,shift,det,cycle,mul,plus,adj]
  ring

theorem pencil_iff (d : ℤ) :
    Equations n d X Y Z ↔ (cycle n X Y Z).r=0 ∧
      ∀ t : ℤ, pencil n t X Y Z=det X Y Z*(n+t^3)+9*d*t := by
  constructor
  · intro h
    refine ⟨h.zero,fun t => ?_⟩
    rw [pencil_identity,h.target,h.last]
    ring
  rintro ⟨f,h⟩
  have a := h 1
  have b := h (-1)
  rw [pencil_identity] at a b
  norm_num at a b
  constructor <;> omega

def minor (x y : Vec ℤ) := x.r*y.s-x.s*y.r

def minors (q : ℤ) (X Y : Vec ℤ) := q∣minor X Y ∧
  q∣X.s*Y.t-X.t*Y.s ∧ q∣X.t*Y.r-X.r*Y.t

theorem shift_part (n : ℤ) (X Y : Vec ℤ) :
    (mul n (adj n X) Y).s=
      X.r*minor X Y+n*X.s*(X.s*Y.t-X.t*Y.s)+n*X.t*(X.t*Y.r-X.r*Y.t) := by
  simp only [mul,adj,minor]
  ring

theorem divides_part {m : ℤ} (h : minors m X Y) : m∣(mul n (adj n X) Y).s := by
  rw [shift_part]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2.1 _))
    (dvd_mul_of_dvd_right h.2.2 _)

theorem minor_bound {m d : ℤ} (e : Equations n d X Y Z) (u : minors m X Y)
    (v : minors m Y Z) (w : minors m Z X) : m∣9*d ∧ m∣det X Y Z := by
  constructor
  · rw [←e.target,cycle]
    exact dvd_add (divides_part n X Y u)
      (dvd_add (divides_part n Y Z v) (divides_part n Z X w))
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right v.2.1 _) (dvd_mul_of_dvd_right w.2.1 _))
    (dvd_mul_of_dvd_right u.2.1 _)

#print axioms pencil_identity
#print axioms pencil_iff
#print axioms minor_bound

end ThreeCubesResearch.CycleGrid
