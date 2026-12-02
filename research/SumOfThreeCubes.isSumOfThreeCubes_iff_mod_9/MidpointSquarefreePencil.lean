import MidpointPrimeDirections

/-! Homogeneous conic parametrizations of a quadratic cone, and an
integral three-point local model at the moving prime. -/
namespace ThreeCubesResearch.MidpointSquarefreePencil
open MidpointPrimeDirections

abbrev Four (K : Type*) := Fin 4 → K

def quad {K : Type*} [CommRing K] (a b c : K) (U : Four K) :=
  3*(a*U 0^2+b*U 1^2+c*U 2^2)+3*U 3*(a^2*U 0+b^2*U 1+c^2*U 2)+U 3^2*cubes a b c

def polar {K : Type*} [CommRing K] (a b c : K) (U W : Four K) :=
  quad a b c (U+W)-quad a b c U-quad a b c W

def chord {K : Type*} [CommRing K] (a b c : K) (B W : Four K) : Four K :=
  fun i => quad a b c W*B i-polar a b c B W*W i

private theorem add_scale {K : Type*} [CommRing K] (a b c r s : K) (U W : Four K) :
    quad a b c (fun i => r*U i+s*W i)=
      r^2*quad a b c U+r*s*polar a b c U W+s^2*quad a b c W := by
  dsimp [polar,quad,Pi.add_apply];ring

theorem isotropic {K : Type*} [CommRing K] (a b c : K) (B W : Four K)
    (zero : quad a b c B=0) : quad a b c (chord a b c B W)=0 := by
  have eq : chord a b c B W=fun i => quad a b c W*B i+(-polar a b c B W)*W i := by
    funext i;dsimp [chord];ring
  rw [eq,add_scale,zero];ring

theorem at_point {K : Type*} [CommRing K] (a b c t : K) (B X : Four K)
    (zero : quad a b c X=0) :
    chord a b c B (fun i => t*X i)=fun i => -t^2*polar a b c B X*X i := by
  have scale : quad a b c (fun i => t*X i)=t^2*quad a b c X := by
    dsimp [quad];ring
  have lin : polar a b c B (fun i => t*X i)=t*polar a b c B X := by
    dsimp [polar,quad,Pi.add_apply];ring
  funext i
  dsimp only [chord]
  rw [scale,zero,lin];ring

theorem at_ruling {K : Type*} [CommRing K] (a b c p : K) (B T U : Four K)
    (t : quad a b c T=0) (orth : polar a b c B T=0) (i : Fin 4) :
    chord a b c B (fun j => T j+p*U j) i =
      p*(polar a b c T U*B i-polar a b c B U*T i+
      p*(quad a b c U*B i-polar a b c B U*U i)) := by
  have expand : quad a b c (fun j => T j+p*U j)=
      p*polar a b c T U+p^2*quad a b c U := by
    simpa [t] using add_scale a b c 1 p T U
  have lin : polar a b c B (fun j => T j+p*U j)=p*polar a b c B U := by
    dsimp [polar,quad,Pi.add_apply] at orth ⊢
    linear_combination orth
  dsimp only [chord]
  rw [expand,lin];ring

theorem congruent_line {K : Type*} [CommRing K] (a b c x y z p D : K)
    (level : cubes a b c=p*D) :
    quad a b c ![a+p*x,b+p*y,c+p*z,1]=
      p*(7*D+9*(a^2*x+b^2*y+c^2*z)+3*p*(a*x^2+b*y^2+c*z^2)) := by
  dsimp [quad,cubes] at *
  linear_combination 7*level

theorem first_value {K : Type*} [CommRing K] (a b c x y z p D : K)
    (level : cubes a b c=p*D) :
    cubes (a+p*x) (b+p*y) (c+p*z)=
      p*(D+3*(a^2*x+b^2*y+c^2*z)+3*p*(a*x^2+b*y^2+c*z^2)+p^2*cubes x y z) := by
  dsimp [cubes] at *
  linear_combination level

theorem normalized_values {K : Type*} [Field K] (D A : K) (three : (3:K)≠0)
    (d : D≠0) (root : 7*D+9*A=0) :
    (D+3*A)/D= -4/3 ∧ -3*(D+A)/D-1= -5/3 := by
  constructor <;> field_simp
  · linear_combination root
  · linear_combination -root

#print axioms isotropic
#print axioms at_ruling
#print axioms congruent_line
#print axioms normalized_values
end ThreeCubesResearch.MidpointSquarefreePencil
