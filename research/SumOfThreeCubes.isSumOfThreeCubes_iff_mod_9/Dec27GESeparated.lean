import Dec27GEEndpoints
import Mathlib.Data.ZMod.Basic

/-! A separated norm condition from a cyclic chord with one
denominator-three ordinate. -/

namespace ThreeCubesResearch.Dec27GE.Separated

variable {R : Type*} [CommRing R]

def F (S d u v : R) : R :=
  S^3+2*d*(u^2*(d*u^2-3*S)^2+27*v^2*(d*v^2-S)^2)

theorem expand (S d u v : R) :
    (2*(u^2+3*v^2)*d-5*S)^3 + (4*S-(u^2+3*u*v+3*v^2)*d)^3 +
      (4*S-(u^2-3*u*v+3*v^2)*d)^3 = 3*F S d u v := by
  unfold F
  ring

theorem lift {m S d u v : ℤ} (h : F S d u v=m) :
    ∃ x y z : ℤ, x^3+y^3+z^3=3*m :=
  ⟨_,_,_,(expand S d u v).trans (by rw [h])⟩

theorem homogeneous (S d u v t : R) :
    F (t*S) (t*d) u v=t^3*F S d u v := by
  unfold F
  ring

theorem repeated (x y : R) : F (x+2*y) (4*x+5*y) 1 0 = 9*(x^3+2*y^3) := by
  unfold F
  ring

theorem small (S d : R) :
    F S d 1 1=S^3+72*d*S^2-120*d^2*S+56*d^3 := by
  unfold F
  ring

theorem incidence (S d u v : R) :
    let X := 2*(u^2+3*v^2)*d-5*S
    let Y := 4*S-(u^2+3*u*v+3*v^2)*d
    let Z := 4*S-(u^2-3*u*v+3*v^2)*d
    (Y+Z)*u^3+(Z+X)*(u-3*v)^3+(X+Y)*(u+3*v)^3 =
      6*S*u*(u-3*v)*(u+3*v) := by
  dsimp
  ring

theorem level (S d j u v : ℤ) (total : 3*S=(u^2+3*v^2)*d+u*v*j) :
    F S d u v-S^3 =
      2*d*u^2*v^2*((u^2+3*v^2)*(3*d^2+j^2)+12*u*v*d*j) := by
  unfold F
  rw [show 27*v^2*(d*v^2-S)^2=3*v^2*(3*d*v^2-3*S)^2 by ring,total]
  ring

theorem first_point (S d j u v : ℤ) (total : 3*S=(u^2+3*v^2)*d+u*v*j) :
    let m := F S d u v
    let H := (u^2+3*v^2)*(3*d^2+j^2)+12*u*v*d*j
    Gap.Endpoint (3*m) (3*S) (6*d*u^2) (-2*v*(u*d+v*j)) (9*v^2*H) := by
  dsimp [Gap.Endpoint]
  constructor
  · rw [total]
    ring
  · linear_combination -27*level S d j u v total

theorem second_point (S d j u v : ℤ) (total : 3*S=(u^2+3*v^2)*d+u*v*j) :
    let m := F S d u v
    let H := (u^2+3*v^2)*(3*d^2+j^2)+12*u*v*d*j
    let A := 18*d*v^2
    let V₃ := -2*u*(3*v*d+u*j)
    let M := 3*u^2*H
    (6*(3*S)-A)^2+3*V₃^2=4*M ∧ A*M=9*(3*m)-(3*S)^3 := by
  dsimp
  constructor
  · rw [total]
    ring
  · linear_combination -27*level S d j u v total

theorem hard_example :
    F (3:ℤ) 1 1 1=371 ∧
    Gap.Endpoint 1113 9 6 (-12) 1548 ∧
    (6*9-18:ℤ)^2+3*(-16)^2=4*516 ∧
    (18:ℤ)*516=9*1113-9^3 ∧
    Gap.Lifts 1113 9 252 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_,-7,5,11,?_,?_,?_⟩ <;> decide

theorem no_lift_at_1113 : ¬ Gap.Lifts 1113 9 1548 ∧ ¬ Gap.Lifts 1113 9 516 := by
  have eq {x y z M : ℤ} (h : x^3+y^3+z^3=1113) (s : x+y+z=9)
      (u : x^2+y^2+z^2-x*y-y*z-z*x=M) :
      3*x^3-3*9*x^2+(9^2-M)*x-1113+9*M=0 := by
    have id : 3*x^3-3*(x+y+z)*x^2+
        ((x+y+z)^2-(x^2+y^2+z^2-x*y-y*z-z*x))*x-(x^3+y^3+z^3)+
        (x+y+z)*(x^2+y^2+z^2-x*y-y*z-z*x)=0 := by ring
    rwa [s,h,u] at id
  constructor
  · rintro ⟨x,y,z,h,s,u⟩
    have rat : x^3-9*x^2-489*x+4273=0 := by linarith [eq h s u]
    have bad : ∀ t : ZMod 5, t^3-9*t^2-489*t+4273≠0 := by decide
    exact bad x (by exact_mod_cast congrArg (Int.castRingHom (ZMod 5)) rat)
  · rintro ⟨x,y,z,h,s,u⟩
    have rat : x^3-9*x^2-145*x+1177=0 := by linarith [eq h s u]
    have bad : ∀ t : ZMod 3, t^3-9*t^2-145*t+1177≠0 := by decide
    exact bad x (by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) rat)

theorem two_obstruction (S d u v : ℤ) : F S d u v % 8 ≠ 4 := by
  intro h
  have eq : F S d u v = S^3+2*(d*((u*(d*u^2-3*S))^2+27*(v*(d*v^2-S))^2)) := by
    unfold F
    ring
  rw [eq] at h
  have p : (2:ℤ) ∣ S := Int.prime_two.dvd_of_dvd_pow (n:=3) (by omega)
  obtain ⟨s,hs⟩ := p
  rw [hs,show (2*s)^3=8*s^3 by ring] at h
  by_cases e : (2:ℤ) ∣ d
  · obtain ⟨a,ha⟩ := e
    rw [ha,show 2*(2*a*((u*(2*a*u^2-3*(2*s)))^2+27*(v*(2*a*v^2-2*s))^2))=
      16*(a*((u*(a*u^2-3*s))^2+27*(v*(a*v^2-s))^2)) by ring] at h
    omega
  let A := u*(d*u^2-3*(2*s))
  let B := v*(d*v^2-2*s)
  have hw : d*(A^2+27*B^2) ≡ 2 [ZMOD 4] := by
    unfold Int.ModEq
    dsimp [A,B]
    omega
  have bad : ∀ t a b : ZMod 4, t=1 ∨ t=3 → t*(a^2+27*b^2)≠2 := by decide
  have hd : (d:ZMod 4)=1 ∨ (d:ZMod 4)=3 := by
    have r : d ≡ 1 [ZMOD 4] ∨ d ≡ 3 [ZMOD 4] := by
      unfold Int.ModEq
      omega
    rcases r with r|r
    · exact Or.inl (by simpa using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr r)
    · exact Or.inr (by simpa using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr r)
  apply bad d A B hd
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat] using
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hw

#print axioms lift
#print axioms first_point
#print axioms second_point
#print axioms hard_example
#print axioms no_lift_at_1113
#print axioms two_obstruction

end ThreeCubesResearch.Dec27GE.Separated
