import Dec28EBTanTheta
import Dec28EBTanGcd

/-! Integral tangent quotients from the two first derivatives of a binary norm factor. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

variable {R : Type*} [CommRing R]

theorem quotient {n u v d t h : R} {X Y : Vec R} {x y z k : ℤ}
    (L : R → R → R)
    (w : mul n X Y=hh (z:R) d)
    (m : (x:R)^2*u+y^2*v+(z:R)^2*t-n*d^2*h=0)
    (j : ∀ a b : R, N n X ∣ L a b*N n Y-3*((x:R)^2*a+y^2*b))
    (base : ∃ c : R, N n X ∣ ((x:R)+y)^2-3*c)
    (r : Multiplier x y z k) :
    ∃ T, mul n (mul n X X) T =
      sc (k:R) (delta (hh t h) (hh (z:R) d) (L u v) (N n X)) := by
  have e : (x:R)^2*u+y^2*v=n*d^2*h-(z:R)^2*t := by linear_combination m
  have q := j u v
  rw [e] at q
  have l := remainder_divides w q
  let I := annihilator n X (remainder n (L u v) X Y (hh t h))
  have i : N n X ∈ I := norm_mem ..
  have b : N n Y ∈ I := other_mem l
  have f (a c : R) : 3*((x:R)^2*a+y^2*c)∈I := by
    obtain ⟨g,dg⟩ := j a c
    rw [show 3*((x:R)^2*a+y^2*c)=L a c*N n Y-g*N n X by linear_combination -dg]
    exact I.sub_mem (I.mul_mem_left _ b) (I.mul_mem_left _ i)
  apply lift_member w
  refine multiplier_mem I ?_ ?_ (third_mem w l) ?_ r
  · simpa using f 1 0
  · simpa using f 0 1
  intro i3
  obtain ⟨c,g,dg⟩ := base
  rw [show ((x:R)+y)^2=g*N n X+c*3 by linear_combination dg]
  exact I.add_mem (I.mul_mem_left _ i) (I.mul_mem_left _ i3)

def omegaE : Eis := ⟨0,1⟩

theorem omega_linear (x y : ℤ) : (x:Eis)+omegaE*y=⟨x,y⟩ := by
  apply QuadraticAlgebra.ext <;> simp [omegaE]

theorem omega_pair (x y : Eis) :
    (x+omegaE*y)*(x+star omegaE*y)=x^2-x*y+y^2 := by
  have i : omegaE+star omegaE = -1 := by
    apply QuadraticAlgebra.ext <;> norm_num [omegaE]
  have j : omegaE*star omegaE = 1 := by
    apply QuadraticAlgebra.ext <;> norm_num [omegaE]
  linear_combination x*y*i+y^2*j

theorem omega_diff (x y u v : Eis) :
    (x+omegaE*y) ∣
      (u+omegaE*v)*((x+y)*(x+star omegaE*y))-3*(x^2*u+y^2*v) := by
  have p : omegaE+star omegaE= -1 := by
    apply QuadraticAlgebra.ext <;> norm_num [omegaE]
  have q : omegaE*star omegaE=1 := by
    apply QuadraticAlgebra.ext <;> norm_num [omegaE]
  refine ⟨-((u+v)*(x+star omegaE*y)+(x+y)*(u+star omegaE*v)),?_⟩
  linear_combination (2*x*y*(u+v)+x^2*v+y^2*u)*p+(y^2*(u+v)+2*y*v*(x+y))*q

#print axioms quotient
#print axioms omega_diff

end ThreeCubesResearch.FixedGrid
