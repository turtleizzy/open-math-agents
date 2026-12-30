import Dec30NXSixGrid

/-! The Pell unit and its scalar action on the starting line modulo the cofactor of three. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

/-- Cube congruence at one modulus, before lifting to all powers. -/
def CubeMod (m x : ℤ) := ∃ t : ℤ, t^3 ≡ x [ZMOD m]

variable {w x y : ℤ}

theorem CubeMod.change (h : CubeMod w x) (i : x ≡ y [ZMOD w]) : CubeMod w y := by
  obtain ⟨a,b⟩ := h
  exact ⟨a,b.trans i⟩

theorem CubeMod.minus (h : CubeMod w x) : CubeMod w (-x) := by
  obtain ⟨a,b⟩ := h
  exact ⟨-a,by rw [show (-a)^3= -(a^3) by ring]; exact b.neg⟩

theorem CubeMod.times (h : CubeMod w x) (i : CubeMod w y) : CubeMod w (x*y) := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := i
  exact ⟨a*c,by rw [mul_pow]; exact b.mul d⟩

theorem CubeMod.square (h : CubeMod w x) : CubeMod w (x^2) := by
  rw [sq];exact h.times h

theorem CubeMod.invert (h : CubeMod w x) (i : x*y ≡ 1 [ZMOD w]) : CubeMod w y := by
  apply (h.square.times (show CubeMod w (y^3) from ⟨y,.refl _⟩)).change
  rw [show x^2*y^3=(x*y)^2*y by ring]
  simpa using (i.pow 2).mul_right y

theorem CubeMod.unsquare (h : CubeMod w (x^2)) (i : x*y ≡ 1 [ZMOD w]) : CubeMod w x := by
  apply (h.square.times (show CubeMod w (y^3) from ⟨y,.refl _⟩)).change
  rw [show (x^2)^2*y^3=(x*y)^3*x by ring]
  simpa using (i.pow 3).mul_right x

theorem CubeMod.lift (h : CubeMod w x) (i : IsCoprime 3 w)
    (j : IsCoprime x w) : Local w x := by
  obtain ⟨t,v⟩ := h
  obtain ⟨a,b⟩ := Int.modEq_iff_dvd.mp v
  have c : IsCoprime (t^3) w := by
    rw [show t^3=x+(-a)*w by linear_combination -b]
    exact j.add_mul_right_left _
  exact away_cube (Int.modEq_iff_dvd.mp v)
    (c.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))) i

structure Anchor (w : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  cls : w%9=4
  row : Row (3*w) a b c d
  ar : (a:ZMod 9)=7
  br : (b:ZMod 9)=4
  cr : (c:ZMod 9)=1
  signs : b*c<0 ∨ (b<0 ∧ c<0 ∧ 0<w)
  cw : w∣c-1 ∨ w∣c+1
  aw : Local w a
  bw : Local w b

namespace Anchor

variable (p : Anchor w)

def disc := p.a^2-4*p.b*p.c
abbrev Sol := Pell.Solution₁ p.disc
def scalar (e : p.Sol) := e.x+(p.b-p.c)*e.y
def Test (e : p.Sol) := ¬3 ∣ e.y ∧ CubeMod w (p.scalar e)

include p in
theorem tri : IsCoprime 3 w := ⟨-(w/3),1,by have := p.cls;omega⟩

theorem discriminant : (p.disc:ZMod 9)=6 := by
  unfold disc;push_cast;rw [p.ar,p.br,p.cr];decide

theorem ramified : 3 ∣ p.disc ∧ ¬9 ∣ p.disc := by
  have i : p.disc ≡ 6 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp
    (by push_cast;exact p.discriminant)
  unfold Int.ModEq at i
  omega

theorem fundamental : ∃ e : p.Sol, Pell.IsFundamental e := by
  apply Pell.IsFundamental.exists_of_not_isSquare
  · unfold disc
    rcases p.signs with i|⟨i,j,k⟩
    · nlinarith [i,sq_nonneg p.a]
    rw [show p.a^2-4*p.b*p.c=(p.b-p.c)^2+3*w*(3*w-2*p.b-2*p.c) by
      linear_combination (p.a+3*w-p.b-p.c)*p.row.level]
    have : 0 < 3*w-2*p.b-2*p.c := by omega
    positivity
  rintro ⟨t,l⟩
  apply p.ramified.2
  have j : 3 ∣ t^2 := by rw [sq,←l];exact p.ramified.1
  obtain ⟨v,e⟩ := Int.prime_three.dvd_of_dvd_pow j
  exact ⟨v*v,by rw [l,e];ring⟩

theorem scalar_mul (e f : p.Sol) :
    p.scalar (e*f) ≡ p.scalar e*p.scalar f [ZMOD w] := by
  apply Int.modEq_of_dvd
  refine ⟨-3*(p.a-p.b-p.c)*e.y*f.y,?_⟩
  unfold scalar
  rw [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
  have d : (p.b-p.c)^2-p.disc= -3*w*(p.a-p.b-p.c) := by
    unfold disc
    linear_combination -(p.a-p.b-p.c)*p.row.level
  linear_combination e.y*f.y*d

theorem scalar_inv (e : p.Sol) : p.scalar e*p.scalar e⁻¹ ≡ 1 [ZMOD w] := by
  have h := (p.scalar_mul e e⁻¹).symm
  rw [mul_inv_cancel] at h
  simpa [scalar] using h

theorem scalar_unit (e : p.Sol) : IsCoprime (p.scalar e) w := by
  obtain ⟨k,h⟩ := Int.modEq_iff_dvd.mp (p.scalar_inv e)
  exact ⟨p.scalar e⁻¹,k,by linear_combination -h⟩

#print axioms fundamental
#print axioms scalar_mul
end Anchor

end Turn

end ThreeCubesResearch.Bridge
