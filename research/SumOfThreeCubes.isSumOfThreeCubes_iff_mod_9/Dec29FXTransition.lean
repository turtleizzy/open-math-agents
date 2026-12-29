import Dec29FXFactor

/-!
Coefficient maps on the four possible blocks in the transition region.
The variables denote rows (a,x,z), (u,b,y), (0,v,c).
-/

namespace ThreeCubesResearch.FX

def second (a b c x y u v : ℤ) : ℤ :=
  a*b+b*c+c*a-u*x-v*y

def determinant (a b c x y z u v : ℤ) : ℤ :=
  a*b*c-u*c*x-v*a*y+u*v*z

def Accept (a b c x y z u v : ℤ) : Prop :=
  Passes (a+b+c) (second a b c x y u v) (determinant a b c x y z u v)

def freeY (a b c x e u v : ℤ) : ℤ :=
  v*(a*b+b*c+c*a-u*x-e)

def freeZ (a b c x y D u v : ℤ) : ℤ :=
  u*v*(D-a*b*c+u*c*x+v*a*y)

variable {u v : ℤ}

theorem regular (hu : u^2=1) (hv : v^2=1) (a b c x y z e D : ℤ) :
    (second a b c x y u v=e ∧ determinant a b c x y z u v=D) ↔
      (y=freeY a b c x e u v ∧ z=freeZ a b c x y D u v) := by
  have vi : v*v=1 := by rw [←sq,hv]
  have wi : u*v*(u*v)=1 := by rw [←sq,mul_pow,hu,hv,mul_one]
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · unfold freeY second
      rw [show a*b+b*c+c*a-u*x-(a*b+b*c+c*a-u*x-v*y)=v*y by ring,←mul_assoc,vi,one_mul]
    · unfold freeZ determinant
      rw [show a*b*c-u*c*x-v*a*y+u*v*z-a*b*c+u*c*x+v*a*y=u*v*z by ring,
        ←mul_assoc,wi,one_mul]
  · rintro ⟨hy,hz⟩
    constructor
    · unfold second
      rw [hy,freeY,←mul_assoc v,vi]
      ring
    · unfold determinant
      rw [hz,freeZ,←mul_assoc (u*v),wi]
      ring

theorem first (a b c x y z v : ℤ) :
    Accept a b c x y z 0 v ↔ Cube a ∧ Quadratic (b+c) (b*c-v*y) := by
  rw [Accept,show a+b+c=a+(b+c) by ring,
    show second a b c x y 0 v=a*(b+c)+(b*c-v*y) by unfold second; ring,
    show determinant a b c x y z 0 v=a*(b*c-v*y) by unfold determinant; ring]
  exact block_factor _ _ _

theorem last (a b c x y z u : ℤ) :
    Accept a b c x y z u 0 ↔ Cube c ∧ Quadratic (a+b) (a*b-u*x) := by
  rw [Accept,show a+b+c=c+(a+b) by ring,
    show second a b c x y u 0=c*(a+b)+(a*b-u*x) by unfold second; ring,
    show determinant a b c x y z u 0=c*(a*b-u*x) by unfold determinant; ring]
  exact block_factor _ _ _

theorem upper (a b c x y z : ℤ) :
    Accept a b c x y z 0 0 ↔ Cube a ∧ Cube b ∧ Cube c := by
  simpa [Accept,second,determinant] using passes_iff a b c

theorem one_unit (hu : u^2=1) (a b x d : ℤ) :
    a*b-u*x=d ↔ x=u*(a*b-d) := by
  have ui : u*u=1 := by rw [←sq,hu]
  constructor
  · rintro rfl
    rw [sub_sub_cancel,←mul_assoc,ui,one_mul]
  · rintro rfl
    rw [←mul_assoc u,ui,one_mul,sub_sub_cancel]

#print axioms regular
#print axioms first
#print axioms last
#print axioms upper
#print axioms one_unit

end ThreeCubesResearch.FX
