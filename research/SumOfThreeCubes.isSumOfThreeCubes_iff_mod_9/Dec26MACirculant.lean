import Dec27ReciprocalMatch

/-! The incidence condition for a plane with a circulant norm relation.
Its converse holds over any field when the first two cubes do not cancel. -/
namespace ThreeCubesResearch.Circulant

section
variable {K : Type*} [CommRing K]

def N (a e s : K) := a^3+e^3+s^3-3*a*e*s
def Hesse (p q Z : K) := p^3+q^3+3*Z*p*q
def D (a e s : K) := a^2-e*s
def E (a e s : K) := e^2-a*s
def J (a e s : K) := s^2-a*e

theorem product (a e s X Y Z : K) :
    N (s*X+a*Y+e*Z) (e*X+s*Y+a*Z) (a*X+e*Y+s*Z)=
      N a e s*N X Y Z := by
  unfold N
  ring

theorem dual (a e s : K) :
    N (D a e s) (E a e s) (J a e s)=(N a e s)^2 ∧
    D (D a e s) (E a e s) (J a e s)=a*N a e s ∧
    E (D a e s) (E a e s) (J a e s)=e*N a e s ∧
    J (D a e s) (E a e s) (J a e s)=s*N a e s := by
  unfold D E J N
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

theorem inverse_coordinates (X Y Z p q : K) :
    let a := Y^2*p-X*Y*q-X^2*Z
    let e := -X*Y*p+X^2*q-Y^2*Z
    let s := X^2*p+Y^2*q+X*Y*Z
    let t := X^3+Y^3
    s*X+a*Y=t*p ∧ e*X+s*Y=t*q ∧ a*X+e*Y= -(t*Z) ∧
      N a e s=t^2*(Hesse p q Z-Z^3) := by
  dsimp only
  refine ⟨by ring,by ring,by ring,?_⟩
  unfold N Hesse
  ring

end

section
variable {K : Type*} [CommRing K] [IsDomain K] {a e s t X Y Z p q : K}

theorem incidence (ht : t≠0) (hn : N a e s=t^3)
    (hl : a*X+e*Y+t*Z=0) (hp : s*X+a*Y=t*p) (hq : e*X+s*Y=t*q) :
    Hesse p q Z=X^3+Y^3+Z^3 := by
  have h := product a e s X Y 0
  simp only [mul_zero,add_zero,hp,hq,show a*X+e*Y= -(t*Z) by linear_combination hl,hn] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  unfold Hesse
  unfold N at h
  linear_combination h

theorem incidence_iff (h : X^3+Y^3≠0) :
    Hesse p q Z=X^3+Y^3+Z^3 ↔
    ∃ a e s t : K, t≠0 ∧ N a e s=t^3 ∧ a*X+e*Y+t*Z=0 ∧
      s*X+a*Y=t*p ∧ e*X+s*Y=t*q := by
  constructor
  · intro hn
    obtain ⟨hp,hq,hl,he⟩ := inverse_coordinates X Y Z p q
    exact ⟨_,_,_,_,h,by rw [he,hn];ring,by rw [hl];ring,hp,hq⟩
  · rintro ⟨_,_,_,_,ht,hn,hl,hp,hq⟩
    exact incidence ht hn hl hp hq

end

#print axioms product
#print axioms dual
#print axioms inverse_coordinates
#print axioms incidence
#print axioms incidence_iff
end ThreeCubesResearch.Circulant
