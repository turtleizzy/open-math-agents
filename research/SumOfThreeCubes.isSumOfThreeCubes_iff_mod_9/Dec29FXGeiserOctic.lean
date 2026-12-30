import Dec29FXGeiserQuad

/-! An exact octic composition formula over a commutative ring. -/

namespace ThreeCubesResearch.FX.Geiser
variable {R : Type*} [CommRing R] {A : Triple R → Triple R}

def delta (A : Triple R → Triple R) (x : Triple R) : R :=
  c A x * coef₂ A x + b A x * coef₁ A x

theorem cubic_psi (h : quadratic A) (x p : Triple R) :
    bracket (psi A x) (A (psi A x)) p = delta A x * bracket x (A x) p := by
  rw [residual h,psi,swap_frame,delta]
  ring

theorem b_psi (h : quadratic A) (x : Triple R) :
    b A (psi A x) = -(b A x)*(delta A x)^2 := by
  rw [b,residual h,psi,swap_frame,paired h,last_three,repeat_last]
  simp only [delta,b,c]
  ring

theorem c_psi (h : quadratic A) (x : Triple R) :
    c A (psi A x) = coef₂ A x*(delta A x)^2 := by
  rw [c,residual h,psi,swap_frame,h x (A x) (coef₁ A x) (coef₂ A x),last_three,repeat_last]
  simp only [delta,b,c]
  ring

theorem involution (h : quadratic A) (x : Triple R) (i : Fin 3) :
    psi A (psi A x) i = (delta A x)^3 * x i := by
  rw [psi,b_psi h,c_psi h,residual h,psi]
  simp only [join,delta]
  ring

theorem shift (h : quadratic A) (x : Triple R) (m : R) :
    let z := join x (A x) (-m) 1
    psi A x = join x z (bracket x z (A z)) (-bracket x z (mixed A x z)) := by
  intro z
  have last (w : Triple R) : bracket x z w = bracket x (A x) w := by
    simp only [z,join,bracket]
    ring
  have first : bracket x z (A z) = c A x-m*b A x := by
    rw [last]
    change bracket x (A x) (A (join x (A x) (-m) 1)) = _
    rw [line h]
    ring
  have second : bracket x z (mixed A x z) = b A x := by
    rw [last]
    have e : mixed A x z = trio (A x) (mixed A x (A x)) (A (A x)) (-2*m) 1 0 := by
      have t := paired h x (A x) 1 0 (-m) 1
      rw [show join x (A x) 1 0=x by funext i; simp [join]] at t
      rw [show z=join x (A x) (-m) 1 from rfl,t]
      funext i
      simp only [trio]
      ring
    rw [e,last_three,repeat_last,b]
    ring
  rw [first,second]
  funext i
  simp only [psi,z,join]
  ring

#print axioms cubic_psi
#print axioms b_psi
#print axioms c_psi
#print axioms involution
#print axioms shift
end ThreeCubesResearch.FX.Geiser
