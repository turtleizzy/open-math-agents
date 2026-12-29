import Dec29GridDetExpansion

/-! The normalized product for three cubic embeddings and both quadratic embeddings. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
open CubicBalance.CREstimate
noncomputable section
variable {z X Y : ℂ}

theorem cubes (hs : X+Y= -2) (hp : 2*X*Y=3) :
    X^3+Y^3=1 ∧ 2*(X^3-Y^3)^2= -25 := by
  have h : X^3+Y^3=1 := by
    linear_combination ((X+Y)^2-2*(X+Y)+4-3*X*Y)*hs+3*hp
  exact ⟨h,by linear_combination 2*(X^3+Y^3+1)*h-((2*X*Y)^2+6*X*Y+9)*hp⟩

def relative (X Y z : ℂ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) :=
  normalized X Y z q A B * normalized X Y (z*w) q A B *
    normalized X Y (z*w^2) q A B

def part (X Y n a b c : ℂ) := c^3+n*a^3*X^3+n^2*b^3*Y^3-9/2*n*c*a*b

theorem relative_eq (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (hq : q≠0) (A : Vec ℤ) (B : Vec Eis) :
    relative X Y z q A B =
      part X Y n (first n q A B) (second n q A B) (balance n q A B) := by
  unfold relative part
  rw [normalized_eq hz hs hp hq,normalized_eq (step hz) hs hp hq,
    normalized_eq (step' hz) hs hp hq,mul_pow z w 2,mul_pow z (w^2) 2,fourth]
  generalize ((first n q A B:ℚ):ℂ)=a
  generalize ((second n q A B:ℚ):ℂ)=b
  generalize ((balance n q A B:ℚ):ℂ)=c
  simp only [← mul_assoc]
  rw [split_norm,mul_pow (a*X) z 3,mul_pow (b*Y) (z^2) 3,← pow_mul,
    show 2*3=3*2 by decide,pow_mul,hz]
  linear_combination -3/2*c*a*b*z^3*hp-9/2*c*a*b*hz

theorem product (hs : X+Y= -2) (hp : 2*X*Y=3) (n a b c : ℚ) :
    8*part X Y n a b c*part Y X n a b c=↑(size n a b c) := by
  obtain ⟨h1,h2⟩ := cubes hs hp
  let e := part X Y n a b c
  let f := part Y X n a b c
  have hsum : e+f=↑(tracePart n a b c) := by
    dsimp [e,f,part,tracePart]
    push_cast
    linear_combination ((n:ℂ)*a^3+(n:ℂ)^2*b^3)*h1
  have hdiff : e-f=(X^3-Y^3)*n*((a:ℂ)^3-n*b^3) := by dsimp [e,f,part];ring
  calc
    _ = 2*(e+f)^2-2*(e-f)^2 := by change 8*e*f=_;ring
    _ = _ := by
      rw [hsum,hdiff,mul_pow,mul_pow]
      unfold size
      push_cast
      linear_combination -(n:ℂ)^2*((a:ℂ)^3-n*b^3)^2*h2

theorem paired (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (hq : q≠0) (A : Vec ℤ) (B : Vec Eis) :
    8*relative X Y z q A B*relative Y X z q A B=↑(value n q A B) := by
  have hy : 2*Y*X=3 := by linear_combination hp
  rw [relative_eq hz hs hp hq,relative_eq hz (by rw [_root_.add_comm];exact hs) hy hq]
  simpa only [Rat.cast_intCast,value,first] using
    product hs hp n (first n q A B) (second n q A B) (balance n q A B)

#print axioms cubes
#print axioms relative_eq
#print axioms product
#print axioms paired
end

end ThreeCubesResearch.GridDet
