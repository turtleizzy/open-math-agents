import Dec26MACirculantReturn

/-! The level-one cubic surface supplies all circulant normals on the open
chart t(s³−a³) ≠ 0. The two displayed integral vectors span the plane
over the rationals whenever the plane equation is nonzero. -/
namespace ThreeCubesResearch.Circulant

variable {K : Type*} [CommRing K]

def link (u v w m : K) := m*v+u*w
def na (u v w m : K) := -u*link u v w m
def ne (u v w m : K) := m*u^2-w*v^2
def ns (u v w m : K) := v*link u v w m
def nt (w m : K) := m^3-w^3

theorem from_point {u v w m : K} (hp : u^3+v^3+w^3=m^3) :
    let a := na u v w m
    let e := ne u v w m
    let s := ns u v w m
    let t := nt w m
    N a e s=t^3 ∧ J a e s=m*link u v w m*t ∧ D a e s=w*link u v w m*t := by
  dsimp only
  unfold N J D na ne ns nt link
  refine ⟨?_,?_,?_⟩
  · linear_combination (m^3-w^3)*(m^3-w^3+u^3+v^3)*hp
  · linear_combination m*(m*v+u*w)*hp
  · linear_combination w*(m*v+u*w)*hp

theorem to_point {a e s t : K} (hn : N a e s=t^3) :
    let u := -a*t
    let v := s*t
    let w := D a e s
    let m := J a e s
    let f := t^2*(s^3-a^3)
    u^3+v^3+w^3=m^3 ∧ na u v w m=f*a ∧ ne u v w m=f*e ∧
      ns u v w m=f*s ∧ nt w m=f*t := by
  dsimp only
  unfold na ne ns nt link D J
  unfold N at hn
  refine ⟨?_,by ring,by ring,by ring,?_⟩
  · linear_combination (a^3-s^3)*hn
  · linear_combination (s^3-a^3)*hn

theorem cross {u v w m : K} (hp : u^3+v^3+w^3=m^3) :
    v*(m*u)-w*(-u^2)= -na u v w m ∧
    w*v^2-u*(m*u)= -ne u v w m ∧ u*(-u^2)-v*v^2= -nt w m := by
  unfold na ne nt link
  exact ⟨by ring,by ring,by linear_combination -hp⟩

theorem plane {u v w m : K} (hp : u^3+v^3+w^3=m^3) (b k : K) :
    na u v w m*(u*b+v^2*k)+ne u v w m*(v*b-u^2*k)+
      nt w m*(w*b+m*u*k)=0 := by
  unfold na ne nt link
  linear_combination -(w*b+m*u*k)*hp

#print axioms from_point
#print axioms to_point
#print axioms cross
#print axioms plane
end ThreeCubesResearch.Circulant
