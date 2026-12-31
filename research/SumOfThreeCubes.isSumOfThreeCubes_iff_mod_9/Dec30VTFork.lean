import Dec30CBTurnGrid

/-! A conic criterion at levels 12 modulo 27. For f=1 the middle entry is a global cube. -/
namespace ThreeCubesResearch.VT.Fork

open NX.Toric Bridge.Turn

set_option maxHeartbeats 2100000

variable {n t f v g h w : ℤ}

def A (v f g : ℤ) := v^2*f*g
def B (w t f : ℤ) := (w*t)^3*f^2
def C (v g : ℤ) := v*g^2
def D (w t v f g : ℤ) := w*t*f*v*g

structure Data (w t v f g h : ℤ) : Prop where
  cls : w%9=4
  conic : w^2*t^3*f^2+v*h*g=3
  sum : v*f+g=w*h
  one : A v f g%9=1
  last : C v g%9=1
  cf : CubeMod w f

namespace Data

variable (q : Data w t v f g h)

include q

theorem row : Row (3*w) (A v f g) (B w t f) (C v g) (D w t v f g) := by
  unfold A B C D
  constructor
  · linear_combination w*q.conic + v*g*q.sum
  ring

theorem tri : IsCoprime 3 w := ⟨-(w/3),1,by have := q.cls;omega⟩

theorem units : IsCoprime v w ∧ IsCoprime f w ∧ IsCoprime g w := by
  have m : v*(-v*h)*f+w*(w*t^3*f^2+v*h^2)=3 := by
    linear_combination q.conic - v*h*q.sum
  have u : IsCoprime (v*f) w := by
    obtain ⟨i,j,e⟩ := q.tri
    exact ⟨i*(-v*h),i*(w*t^3*f^2+v*h^2)+j,by linear_combination i*m + e⟩
  refine ⟨u.of_mul_left_left,u.of_mul_left_right,?_⟩
  rw [show g= -(v*f)+h*w by linear_combination q.sum]
  exact u.neg_left.add_mul_right_left _

theorem primitive : Primitive (A v f g) (B w t f) (C v g) := by
  obtain ⟨a,_,b⟩ := q.units
  have wc : IsCoprime (C v g) w := a.mul_left b.pow_left
  have tc : IsCoprime (C v g) 3 := ⟨1,-3*(C v g/9),by have := q.last;omega⟩
  obtain ⟨i,j,e⟩ := tc.mul_right wc
  exact ⟨j,j,i+j,by linear_combination e+j*q.row.level⟩

theorem full : Full (3*w) (A v f g) (B w t f) (C v g) (D w t v f g) := by
  have c := q.cls
  have i := q.one
  have j := q.last
  have b : B w t f%9=1 := by have := q.row.level;omega
  obtain ⟨u,x,z⟩ := q.units
  have y := q.cf.square
  have k : CubeMod w (v^3*f^2) := (show CubeMod w (v^3) from ⟨v,.refl _⟩).times y
  have a : CubeMod w (A v f g) := by
    refine k.minus.change (Int.modEq_of_dvd ?_)
    exact ⟨v^2*f*h,by unfold A;linear_combination v^2*f*q.sum⟩
  have l : CubeMod w (C v g) := by
    refine k.change (Int.modEq_of_dvd ?_)
    exact ⟨v*h*(g-v*f),by unfold C;linear_combination v*(g-v*f)*q.sum⟩
  have r : Local w (A v f g) := a.lift q.tri ((u.pow_left.mul_left x).mul_left z)
  have s : Local w (B w t f) := by
    unfold B
    rw [sq]
    exact ((q.cf.lift q.tri x).mul (q.cf.lift q.tri x)).scale _
  have o : Local w (C v g) := l.lift q.tri (u.mul_left z.pow_left)
  exact ⟨⟨by omega,(three (by omega)).crt r q.tri⟩,⟨by omega,(three (by omega)).crt s q.tri⟩,
    by omega,(three (by omega)).crt o q.tri⟩

theorem grid (s : n=3*w ∨ n= -(3*w)) (p : 0<w)
    (l : A v f g < 0 ∨ B w t f < 0) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  have m : ∃ a b c, Mixed (3*w) a b c (D w t v f g) ∧ Full (3*w) a b c (D w t v f g) := by
    have e := q.row.level
    rcases l with i|i
    · exact full_sign q.row q.primitive q.full i (by omega)
    obtain ⟨a,b,c⟩ := q.full
    obtain ⟨u,x,y,z⟩ := q.primitive
    exact full_sign (a:=B w t f) (b:=A v f g) (c:=C v g)
      ⟨by linear_combination e,by linear_combination q.row.cube⟩
      ⟨x,u,y,by linear_combination z⟩ ⟨b,a,c⟩ i (by omega)
  obtain ⟨a,b,c,r,u⟩ := m
  rw [←scale_one] at u ⊢
  have y := u.tripled (dvd_mul_right _ _)
  rcases s with rfl | rfl
  · exact local_grid_of (by omega) r y
  exact local_grid_of (by omega) r.minus (by rw [mul_neg];exact y.minus)

#print axioms primitive
#print axioms full
#print axioms grid

end Data


theorem single (c : w%9=4) (q : w^2*t^3+v*h*g=3) (e : v+g=w*h)
    (j : g≡v [ZMOD 9]) (l : v%3=1) : Data w t v 1 g h := by
  have u : v^3 ≡ 1 [ZMOD 9] := by
    apply Int.modEq_of_dvd
    let z := v/3
    rw [show v=3*z+1 by unfold z;omega]
    exact ⟨-3*z^3-3*z^2-z,by ring⟩
  have a : A v 1 g ≡ 1 [ZMOD 9] := by
    unfold A
    rw [mul_one]
    exact (j.mul_left (v^2)).trans (by rwa [←pow_succ])
  have b : C v g ≡ 1 [ZMOD 9] := by
    unfold C
    exact ((j.pow 2).mul_left v).trans (by rwa [←pow_succ'])
  exact ⟨c,by simpa using q,by simpa using e,a,b,1,by simp⟩

#print axioms single

end ThreeCubesResearch.VT.Fork
