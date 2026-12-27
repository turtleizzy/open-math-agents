import Dec27BinaryDelta

/-! A linear change of the two rows lowers the parameter degrees to three and one. -/
namespace ThreeCubesResearch.BinaryFamily.Rotate

section
variable {α : Type*} [CommRing α]

def X (a b t : α) := 3*t^2*a+(8-t^3)*b
def Y (a b t : α) := (4-2*t^3)*a-12*t*b
def mark (a b U z t : α) := X a b t*U+Y a b t*z
def cubic (a b t : α) :=
  (2*t^3-1)*a^3+9*t*a^2*b+9*t^2*a*b^2+(32-t^3)*b^3
def lin (a b U z t : α) := (a^3-8*b^3-3*a^2*b*t)*U+2*((a^3-2*b^3)*t+6*a*b^2)*z
def j (a b c d : α) := a*d-b*c
def value (n a b c d U z t : α) :=
  n*k t*(t*c^2+4*d^2)-(a-t*b)*mark a b U z t

structure Frame (n a b c d U z t : α) : Prop where
  fst : 2*(cubic a b t+n*cubic c d t)=3*j a b c d*mark a b U z t
  snd : lin a b U z t+n*lin c d U z t=6*n*j a b c d*(c+d*t)

theorem invert (a b t : α) :
    12*t*X a b t+(8-t^3)*Y a b t=2*k t^2*a ∧
    (4-2*t^3)*X a b t-3*t^2*Y a b t=2*k t^2*b := by
  unfold X Y k
  constructor <;> ring

theorem det_eq (a b c d t : α) :
    det (X a b t) (Y a b t) (X c d t) (Y c d t)=2*k t^2*j a b c d := by
  unfold X Y det k j
  ring

theorem delta_eq (n a b c d U z t : α) :
    delta n (X a b t) (Y a b t) (X c d t) (Y c d t) U z t=
      4*k t^2*value n a b c d U z t := by
  have h1 : t*X a b t+Y a b t=k t*(a-t*b) := by unfold X Y k; ring
  have h2 : Q (X c d t) (Y c d t) t=4*k t^3*(t*c^2+4*d^2) := by
    unfold Q X Y k
    ring
  unfold delta value mark
  rw [h1,h2]
  ring

theorem first_eq (a b t : α) :
    4*X a b t^3-Y a b t^3=4*k t^2*cubic a b t := by
  unfold X Y k cubic
  ring

theorem second_eq (a b U z t : α) :
    let x := X a b t
    let y := Y a b t
    first (x^3) (x^2*y) (x*y^2) (y^3) t * U+
      second (x^3) (x^2*y) (x*y^2) (y^3) t * z =
        4*k t^4*lin a b U z t := by
  dsimp only
  unfold first second X Y k lin
  ring

theorem offset_eq (c d t : α) :
    offset (X c d t) (Y c d t) t= -12*(c+d*t)*k t^2 := by
  unfold offset X Y k
  ring

variable {n a b c d U z t : α}

theorem Frame.first_line (f : Frame n a b c d U z t) :
    let x := X a b t
    let y := Y a b t
    let p := X c d t
    let q := Y c d t
    4*(x^3+n*p^3)-(y^3+n*q^3)=3*det x y p q*(x*U+y*z) := by
  dsimp only
  rw [det_eq]
  have h := f.fst
  unfold mark at h
  linear_combination first_eq a b t+n*first_eq c d t+2*k t^2*h

theorem Frame.second_line (f : Frame n a b c d U z t) :
    let x := X a b t
    let y := Y a b t
    let p := X c d t
    let q := Y c d t
    first (x^3+n*p^3) (x^2*y+n*p^2*q) (x*y^2+n*p*q^2) (y^3+n*q^3) t*U+
      second (x^3+n*p^3) (x^2*y+n*p^2*q) (x*y^2+n*p*q^2) (y^3+n*q^3) t*z =
        -n*det x y p q*offset p q t := by
  dsimp only
  rw [det_eq,offset_eq]
  have h1 := second_eq a b U z t
  have h2 := second_eq c d U z t
  dsimp only at h1 h2
  unfold first second at h1 h2 ⊢
  linear_combination h1+n*h2+4*k t^4*f.snd

end

open SumOfThreeCubes

theorem Frame.solution {n U z : ℤ} {a b c d t : ℚ}
    (f : Frame (n:ℚ) a b c d U z t)
    (hk : k t ≠ 0) (hj : j a b c d ≠ 0)
    (hd : value (n:ℚ) a b c d U z t ≠ 0)
    (hsq : IsSquare (3*value (n:ℚ) a b c d U z t*U))
    (hdiv : U ∣ n-z^3) : IsSumOfThreeCubes n := by
  refine criterion f.first_line f.second_line ?_ ?_ ?_ hdiv
  · rw [det_eq]
    positivity
  · rw [delta_eq]
    positivity
  · rw [delta_eq]
    obtain ⟨r,hr⟩ := hsq
    refine ⟨2*k t*r,?_⟩
    linear_combination 4*k t^2*hr

#print axioms Frame.solution

end ThreeCubesResearch.BinaryFamily.Rotate
