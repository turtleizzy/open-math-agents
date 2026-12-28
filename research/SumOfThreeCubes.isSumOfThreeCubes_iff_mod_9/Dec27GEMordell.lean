import Dec27GEQuadratic

/-! A Mordell fibration with a map to the split cubic and then to three cubes. -/
namespace ThreeCubesResearch.Dec27GE.Mordell
open ThreeCubesResearch.Dec27GE.Quadratic
variable {K : Type*} [Field K] [CharZero K]

def H (t : K) := (t^3+20)^2+32
def shape (m t x y : K) := y^2=x^3+(32*m)^2*H t

def R (m t y : K) := (y/(32*m)-(t^3+20))/16
def P (m x : K) := 32*m/x

variable {m t x y A B C : K}

theorem rhs (hm : m≠0) (hx : x≠0) (he : shape m t x y) :
    P m x^3*f (R m t y)+(P m x*t)^3*R m t y=m := by
  unfold shape H at he
  unfold P f R
  field_simp
  linear_combination 256*he

theorem split (hm : m≠0) (ht : t≠0) (hx : x≠0) (hr : R m t y≠1)
    (he : shape m t x y) :
    ∃ B, let p := P m x
         let r := R m t y
         let A := 4*p*(r-1)/t
         let C := (1+8*r)*(p*t)/(4*(1-r))
         C^3+A*B*(A+B)=m := by
  have hp : P m x≠0 := by unfold P; exact div_ne_zero (mul_ne_zero (by norm_num) hm) hx
  have hk := mul_ne_zero (mul_ne_zero hp (mul_ne_zero hp ht)) (sub_ne_zero.mpr hr)
  obtain ⟨b,hb⟩ := cover _ _ _ hk
  refine ⟨b,?_⟩
  dsimp
  have e : 4*P m x^2*(R m t y-1)/(P m x*t)=4*P m x*(R m t y-1)/t := by field_simp
  rw [e] at hb
  exact hb.symm.trans (rhs hm hx he)

theorem transfer (hc : C≠0) (he : C^3+A*B*(A+B)=m) :
    ∃ u v z, u^3+v^3+z^3=m ∧ u+v= -A := by
  let l := (A+2*B)/(3*C)
  let z := C+3*A*l^2
  let d := -l*(C+2*z)
  refine ⟨(-A+d)/2,(-A-d)/2,z,?_,by ring⟩
  have h : 3*C*l=A+2*B := by unfold l; field_simp
  rw [←he]
  unfold d z
  linear_combination A*(3*C*l+A+2*B)*h/4

theorem three (hm : m≠0) (ht : t≠0) (hx : x≠0) (hr : R m t y≠1)
    (hc : 1+8*R m t y≠0) (he : shape m t x y) :
    ∃ u v z, u^3+v^3+z^3=m ∧
      u+v=(32*m*(t^3+36)-y)/(4*t*x) := by
  have hp : P m x≠0 := by unfold P; exact div_ne_zero (mul_ne_zero (by norm_num) hm) hx
  obtain ⟨b,hb⟩ := split hm ht hx hr he
  dsimp at hb
  have h' := div_ne_zero (mul_ne_zero hc (mul_ne_zero hp ht))
    (mul_ne_zero (by norm_num : (4:K)≠0) (sub_ne_zero.mpr (Ne.symm hr)))
  obtain ⟨u,v,z,e,h⟩ := transfer h' hb
  refine ⟨u,v,z,e,h.trans ?_⟩
  unfold P R
  field_simp
  ring

end ThreeCubesResearch.Dec27GE.Mordell
#print axioms ThreeCubesResearch.Dec27GE.Mordell.rhs
#print axioms ThreeCubesResearch.Dec27GE.Mordell.split
#print axioms ThreeCubesResearch.Dec27GE.Mordell.transfer
#print axioms ThreeCubesResearch.Dec27GE.Mordell.three
