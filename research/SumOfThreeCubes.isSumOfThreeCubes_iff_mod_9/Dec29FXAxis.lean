import Dec29FXWild

/-!
At a critical point of F + Q use coordinates X = 3x.  The signed
Hessian determinant after adjoining the level multiplier is a square.
-/

namespace ThreeCubesResearch.FX.Axis

open Matrix ThreeCubesResearch.FX.Witt ThreeCubesResearch.FX.Pencil
  ThreeCubesResearch.FX.Wild ThreeCubesResearch.FX.Gauss

variable {R : Type*} [CommRing R]

def Crit (X : Tri R) : Prop :=
  X.1^2=X.2.1+X.2.2 ∧ X.2.1^2=X.1+2*X.2.1-2*X.2.2 ∧
  X.2.2^2=X.1-2*X.2.1+2*X.2.2

def hessian (X : Tri R) : Mat R :=
  !![2*X.1,-1,-1;-1,2*X.2.1-2,2;-1,2,2*X.2.2-2]

def form (X y : Tri R) : R := dot X (sq y) + quad y

theorem classes {K : Type*} [Field K] (X : Tri K) :
    Crit X ↔ X=0 ∨ (∃ c : K, c^3=2 ∧ X=(c^2,c,c)) ∨
      (∃ t : K, t^2= -2 ∧ X=(2,2+t,2-t)) ∨
      (∃ t : K, t^2= -6 ∧ X=(-2,2+t,2-t)) := by
  obtain ⟨x,y,z⟩ := X
  constructor
  · rintro ⟨h,k,l⟩
    change x^2=y+z at h
    change y^2=x+2*y-2*z at k
    change z^2=x-2*y+2*z at l
    have hp : (y-z)*(y+z-4)=0 := by linear_combination k-l
    rcases mul_eq_zero.mp hp with he|hs
    · have hv := sub_eq_zero.mp he
      subst z
      have hx : x=y^2 := by linear_combination -k
      subst x
      have hy : y*(y^3-2)=0 := by linear_combination h
      rcases mul_eq_zero.mp hy with hz|hc
      · left
        subst y
        simp
      · exact .inr (.inl ⟨y,sub_eq_zero.mp hc,rfl⟩)
    · have hx : (x-2)*(x+2)=0 := by linear_combination h+hs
      have hz : z=2-(y-2) := by linear_combination hs
      right
      right
      rcases mul_eq_zero.mp hx with hx|hx
      · have hx' := sub_eq_zero.mp hx
        left
        refine ⟨y-2,?_,?_⟩
        · linear_combination k+hx-2*hs
        · simp [hx',← hz]
      · have hx' : x= -2 := by linear_combination hx
        right
        refine ⟨y-2,?_,?_⟩
        · linear_combination k+hx-2*hs
        · simp [hx',← hz]
  · rintro (h|⟨c,h,hc⟩|⟨t,h,ht⟩|⟨t,h,ht⟩)
    · rw [h]
      simp [Crit]
    · rw [hc]
      simp [Crit]
      all_goals linear_combination c*h
    · rw [ht]
      simp only [Crit]
      exact ⟨by ring,by linear_combination h,by linear_combination h⟩
    · rw [ht]
      simp only [Crit]
      exact ⟨by ring,by linear_combination h,by linear_combination h⟩

theorem first_row (c : R) (hc : c^3=2) :
    let X := (c^2,c,c)
    F X = 8 ∧ quad X = -4 ∧
      c^2*(c+1)^2 * (hessian X).det = -72 := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp only [F]
    linear_combination (c^3+4)*hc
  · simp only [quad]
    linear_combination -2*hc
  · simp [hessian,det_fin_three]
    linear_combination (8*c^5-24*c^3-4*c^2-36)*hc

theorem zero_row (t : R) (ht : t^2= -2) :
    let X := ((2:R),2+t,2-t)
    F X = 0 ∧ quad X = 0 ∧ (hessian X).det = 32 := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp only [F]
    linear_combination 12*ht
  · simp only [quad]
    linear_combination -4*ht
  · simp [hessian,det_fin_three]
    linear_combination -16*ht

theorem second_row (t : R) (ht : t^2= -6) :
    let X := ((-2:R),2+t,2-t)
    F X = -64 ∧ quad X = 32 ∧ (hessian X).det = -96 := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp only [F]
    linear_combination 12*ht
  · simp only [quad]
    linear_combination -4*ht
  · simp [hessian,det_fin_three]
    linear_combination 16*ht

theorem complete_joint (X y : Tri R) (w : R) (hc : Crit X) :
    2*form X (y+mul w X) = 2*form X y + 2*w*dot (sq X) y + w^2*F X := by
  obtain ⟨h,k,l⟩ := hc
  simp [form,mul,quad,dot,Wild.sq,F]
  linear_combination (2*w*y.1+w^2*X.1)*h+
    (2*w*y.2.1+w^2*X.2.1)*k+(2*w*y.2.2+w^2*X.2.2)*l

theorem first_square (c : R) (hc : c^3=2) :
    let X := (c^2,c,c);
    -(F X) * (c^2*(c+1)^2 * (hessian X).det) = 24^2 := by
  dsimp
  obtain ⟨a,_,b⟩ := first_row c hc
  rw [a,b]
  ring

theorem second_square (t : R) (ht : t^2= -6) :
    let X := ((-2:R),2+t,2-t);
    -(F X) * (hessian X).det = (32*t)^2 := by
  dsimp
  obtain ⟨a,_,b⟩ := second_row t ht
  rw [a,b]
  linear_combination -1024*ht

theorem at_two (B b x s v : R) :
    let z := (2*x,s+v,s-v)
    2*B*F z+b*quad z =
      4*(4*B*x^3 + B*s^3 + 3*B*s*v^2 - b*x*s - b*v^2) := by
  simp only [F,quad]
  ring

def sextic (a m n : R) : R :=
  (a^3-6*a*m-2*n)^2 - 36*(m^3+n^2)

theorem conic_coords (x y z : R) :
    let a := 2*x-y-z
    let p := a^2-2*quad (x,y,z)
    p = a^2+a*(y+z)+(y+z)^2+2*(y-z)^2 ∧
      8*F (x,y,z)=a^3+3*p*(y+z) := by
  simp [quad,F]
  constructor <;> ring

theorem scaled_sextic (a m n : R) :
    let p := a^2-2*m
    let b := 8*n-a^3
    2*sextic a m n = 9*p^3-9*a^2*p^2-3*a*b*p-b^2 := by
  simp [sextic]
  ring

theorem from_coords (x y z : R) :
    let a := 2*x-y-z
    let m := quad (x,y,z)
    let p := a^2-2*m
    (3*p*(y-z))^2 = sextic a m (F (x,y,z)) := by
  simp [sextic,quad,F]
  ring

theorem first_fiber (a : R) :
    sextic a (-1) 1 = (a^3+6*a-2)^2 := by
  simp [sextic]
  ring

theorem second_fiber (a : R) :
    sextic a 2 1 = (a-2)^2*(a+4)*(a^3-12*a-20) := by
  simp [sextic]
  ring

theorem elliptic_chart (t : R) :
    (-36*t+12)^3-432=36^2*(1-12*t+36*t^2-36*t^3) := by ring

theorem first_roots (a : R) :
    let c := a^2-a+4
    c^2-3*c-9*a = (a-2)*(a^3+6*a-2) ∧
      c^3-54 = (a^3-3*a^2+9*a-5)*(a^3+6*a-2) := by
  dsimp
  constructor <;> ring

#print axioms conic_coords
#print axioms scaled_sextic
#print axioms from_coords
#print axioms first_fiber
#print axioms second_fiber
#print axioms elliptic_chart
#print axioms first_roots
#print axioms classes
#print axioms first_row
#print axioms zero_row
#print axioms second_row
#print axioms complete_joint
#print axioms first_square
#print axioms second_square
#print axioms at_two

end ThreeCubesResearch.FX.Axis
