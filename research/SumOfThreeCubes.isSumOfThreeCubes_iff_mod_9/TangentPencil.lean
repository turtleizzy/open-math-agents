import BinaryTangent
import CubicPath

/-! A family of integral binary cubic forms obtained from two directions in
one tangent plane. A common factor at 2 and 3 is divided out of every
coefficient, so two coprime endpoint denominators suffice. -/

namespace ThreeCubesResearch.TangentPencil

open CubicPath

variable {R : Type*} [CommRing R]

def surface (n : R) (W : Point R) :=
  W 0^3+W 1^3+W 2^3-n*W 3^3

def triple (n : R) (P U V : Point R) :=
  P 0*U 0*V 0+P 1*U 1*V 1+P 2*U 2*V 2-n*P 3*U 3*V 3

def lin (x y : R) (U V : Point R) : Point R := fun i => x*U i+y*V i

def third (n : R) (P U : Point R) : Point R :=
  fun i => surface n U*P i-3*mix n U P*U i

theorem third_on {n : R} {P U : Point R} (hp : On n P) (hu : mix n P U=0) :
    On n (third n P U) := by
  have ht : P 0^2*U 0+P 1^2*U 1+P 2^2*U 2=n*P 3^2*U 3 := sub_eq_zero.mp hu
  have h := BinaryTangent.tangent hp ht
  simpa only [On,third,surface,mix,mul_comm (U 0^2) (P 0),mul_comm (U 1^2) (P 1),
    mul_comm (U 2^2) (P 2),mul_assoc,mul_left_comm,mul_comm] using h

theorem mix_lin (n : R) (P U V : Point R) (x y : R) :
    mix n P (lin x y U V)=x*mix n P U+y*mix n P V := by
  simp [mix,lin]; ring

theorem third_scale (n : R) (P U : Point R) (r : R) :
    third n P (scale r U)=scale (r^3) (third n P U) := by
  funext i; simp [third,surface,mix,scale]; ring

private def crossTerm (n : R) (P U V : Point R) : Point R := fun i =>
  mix n U V*P i-mix n U P*V i-2*triple n P U V*U i

def atBinary (A B C D : Point R) (x y : R) : Point R := fun i =>
  A i*x^3+B i*x^2*y+C i*x*y^2+D i*y^3

theorem expand (n : R) (P U V : Point R) (x y : R) :
    third n P (lin x y U V)=atBinary (third n P U) (scale 3 (crossTerm n P U V))
      (scale 3 (crossTerm n P V U)) (third n P V) x y := by
  funext i; simp [third,surface,mix,lin,atBinary,scale,crossTerm,triple]; ring

/-- Every parameter gives a rational three-cube representation whenever
the denominator is nonzero. Its two endpoint values are coprime. -/
def BinaryFamily (n : ℤ) : Prop :=
  ∃ A B C D : Point ℤ, (∀ x y : ℤ, On n (atBinary A B C D x y)) ∧ IsCoprime (A 3) (D 3)

theorem normalized_tangents {n g h : ℤ} {P U V A : Point ℤ} (hP : On n P)
    (hU : mix n P U=0) (hV : mix n P V=0)
    (hg : g*h=6) (hA : third n P U=scale g A) (h6 : IsCoprime (A 3) 6)
    (hUV : IsCoprime (A 3) (third n P V 3)) : ∃ B C D : Point ℤ,
      (∀ x y : ℤ, third n P (lin x (6*y) U V)=scale g (atBinary A B C D x y)) ∧
      (∀ x y : ℤ, On n (atBinary A B C D x y)) ∧ IsCoprime (A 3) (D 3) := by
  let B := scale (3*h) (crossTerm n P U V)
  let C := scale (18*h) (crossTerm n P V U)
  let D := scale (36*h) (third n P V)
  have h6h : IsCoprime (A 3) h := (hg ▸ h6 : IsCoprime (A 3) (g*h)).of_mul_right_right
  have h36 : IsCoprime (A 3) 36 := by simpa using (h6.pow_right (n:=2))
  have he (x y : ℤ) : third n P (lin x (6*y) U V)=scale g (atBinary A B C D x y) := by
    rw [expand,hA]; funext i
    simp only [atBinary,scale,B,C,D]
    linear_combination -(3*crossTerm n P U V i*x^2*y +
      18*crossTerm n P V U i*x*y^2+36*third n P V i*y^3)*hg
  refine ⟨B,C,D,he,?_,(h36.mul_right h6h).mul_right hUV⟩
  intro x y
  have hraw := third_on hP (show mix n P (lin x (6*y) U V)=0 by rw [mix_lin,hU,hV]; ring)
  rw [he] at hraw
  have hg0 : g≠0 := by intro e; simp [e] at hg
  unfold On scale at hraw
  apply mul_left_cancel₀ (pow_ne_zero 3 hg0)
  linear_combination hraw

theorem of_tangents {n g h : ℤ} {P U V A : Point ℤ} (hP : On n P)
    (hU : mix n P U=0) (hV : mix n P V=0)
    (hg : g*h=6) (hA : third n P U=scale g A) (h6 : IsCoprime (A 3) 6)
    (hUV : IsCoprime (A 3) (third n P V 3)) : BinaryFamily n := by
  obtain ⟨B,C,D,_,hon,hcop⟩ := normalized_tangents hP hU hV hg hA h6 hUV
  exact ⟨A,B,C,D,hon,hcop⟩

theorem scale_target {n : ℤ} (h : BinaryFamily n) (s : ℤ) : BinaryFamily (s^3*n) := by
  obtain ⟨A,B,C,D,on,hcop⟩ := h
  let changeNum := fun (W : Point ℤ) (i : Fin 4) => if i=3 then W i else s*W i
  refine ⟨changeNum A,changeNum B,changeNum C,changeNum D,?_,hcop⟩
  intro x y
  have ht := on x y
  simp only [On,atBinary] at ht
  simp [On,atBinary,changeNum]
  linear_combination s^3*ht

end ThreeCubesResearch.TangentPencil
