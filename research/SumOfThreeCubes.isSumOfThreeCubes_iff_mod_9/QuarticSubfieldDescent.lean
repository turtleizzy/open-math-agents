import Mathlib.Tactic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Rational scalar descent and the arithmetic tests for trace descent of
the quartic identity with coefficient r³ = 432. -/
namespace ThreeCubesResearch.QuarticSubfieldDescent

variable {K : Type*} [Field K] [CharZero K]

def A (r t : K) := 2*t^4-6*r*t^2+72*t+3*r^2
def B (r t : K) := -2*t^4+6*r*t^2+72*t-3*r^2
def C (r t : K) := -12*t^3+24*r*t

omit [CharZero K] in
theorem quartic {r : K} (hr : r^3=432) (t : K) :
    (A r t)^3+(B r t)^3+(C r t)^3=1679616*r*t := by
  dsimp [A,B,C]
  linear_combination (3888*r*t-1728*t^3)*hr

/-- A nonzero common rescaling whose three coordinates lie in F forces
either r to lie in F or the special zero-third-coordinate ratio to do so. -/
theorem subfield_descent (F : Subfield K) {r t l : K} (hr : r^3=432)
    (hn : r∉F) (ht : t≠0) (hl : l≠0)
    (ha : l*A r t∈F) (hb : l*B r t∈F) (hc : l*C r t∈F) :
    t^2=2*r ∧ C r t=0 ∧ r^2/t∈F ∧ (r^2/t)^2=216 := by
  let q := l*t
  have q0 : q≠0 := mul_ne_zero hl ht
  have hq : q∈F := by
    have hx := F.div_mem (F.add_mem ha hb) (natCast_mem F 144)
    have he : (l*A r t+l*B r t)/144=q := by dsimp [A,B,q]; ring
    exact he ▸ hx
  have htarg : r*l^2*q∈F := by
    have hx := F.div_mem (F.add_mem (F.add_mem (F.pow_mem ha 3) (F.pow_mem hb 3))
      (F.pow_mem hc 3)) (natCast_mem F 1679616)
    have he : ((l*A r t)^3+(l*B r t)^3+(l*C r t)^3)/1679616=r*l^2*q := by
      dsimp [q]
      linear_combination l^3/1679616*quartic hr t
    exact he ▸ hx
  let a := r*l^2
  have hA : a∈F := by
    have h := F.div_mem htarg hq
    simpa only [mul_div_cancel_right₀ _ q0] using h
  let b := q*(24*a-12*q^2)
  have hB : b∈F := F.mul_mem hq (F.sub_mem (F.mul_mem (natCast_mem F 24) hA)
    (F.mul_mem (natCast_mem F 12) (F.pow_mem hq 2)))
  have hrb : r*b∈F := by
    have eq : r*b=a*(l*C r t) := by dsimp [b,a,q,C]; ring
    exact eq ▸ F.mul_mem hA hc
  have b0 : b=0 := by
    by_contra nb
    exact hn (by simpa [nb] using F.div_mem hrb hB)
  have rel : 24*a-12*q^2=0 := (mul_eq_zero.mp b0).resolve_left q0
  have t2 : t^2=2*r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hl)
    dsimp [a,q] at rel
    linear_combination -rel/12
  have z : C r t=0 := by dsimp [C]; linear_combination -12*t*t2
  have df : A r t-B r t = -2*r^2 := by
    dsimp [A,B]; linear_combination (4*t^2-4*r)*t2
  have hD := F.div_mem (F.sub_mem hb ha) (F.mul_mem (natCast_mem F 2) hq)
  have eq : (l*B r t-l*A r t)/(2*q)=r^2/t := by
    dsimp [q]
    field_simp
    linear_combination -df
  refine ⟨t2,z,eq ▸ hD,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 ht),t2]
  linear_combination r*hr

private theorem exclude_rat {m : ℕ} (hm : 0<m) (a : ℤ)
    (fin : ∀ z : ZMod 7, z^m≠a) (x : ℚ) : x^m≠a := by
  intro eq
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (K:=ℚ) (R:=ℤ)
    hm (show IsIntegral ℤ (x^m) by rw [eq]; exact isIntegral_algebraMap)
  change (y:ℚ)=x at hy
  rw [←hy] at eq
  have e : y^m=a := by exact_mod_cast eq
  exact fin y (by exact_mod_cast congrArg (Int.castRingHom (ZMod 7)) e)

theorem no_rat_cube (x : ℚ) : x^3≠432 :=
  exclude_rat (by decide) 432 (by decide) x

theorem no_rat_square (x : ℚ) : x^2≠216 :=
  exclude_rat (by decide) 216 (by decide) x

theorem no_rational_specialization {r t l : K} (hr : r^3=432) (ht : t≠0) (hl : l≠0) :
    ¬(l*A r t∈(Rat.castHom K).fieldRange ∧ l*B r t∈(Rat.castHom K).fieldRange ∧
      l*C r t∈(Rat.castHom K).fieldRange) := by
  rintro ⟨ha,hb,hc⟩
  have rn : r∉(Rat.castHom K).fieldRange := by
    rintro ⟨x,hx⟩
    change (x:K)=r at hx
    rw [←hx] at hr
    exact no_rat_cube x (by exact_mod_cast hr)
  obtain ⟨_,_,⟨x,hx⟩,sq⟩ := subfield_descent _ hr rn ht hl ha hb hc
  change (x:K)=r^2/t at hx
  rw [←hx] at sq
  exact no_rat_square x (by exact_mod_cast sq)

/-- Discriminant and norm imply a point on the fixed elliptic curve.
The square extraction in the cubic field and the Mordell--Weil argument
are given separately in the accompanying proof. -/
theorem trace_equation {s h w y : ℚ} (hh : h≠0)
    (norm : w^2=6*h^2-s^3)
    (disc : -16*s^6+40*(6*h^2)*s^3-27*(6*h^2)^2= -3*y^2) :
    let u := w/(3*h)
    let v := y/(6*h^2)
    v^2=1+4*u^2+12*u^4 := by
  dsimp
  field_simp
  rw [show s^6=(s^3)^2 by ring,show s^3=6*h^2-w^2 by linarith] at disc
  linear_combination 27*disc

theorem to_mordell {u v : ℚ} (eq : v^2=1+4*u^2+12*u^4) :
    (12*u*v)^2=(12*u^2)^3+4*(12*u^2)^2+12*(12*u^2) := by
  linear_combination 144*u^2*eq

theorem first_two_descent : ∀ u v z : ZMod 16, (u.val%2=1 ∨ v.val%2=1) →
    z^2≠2*u^4+4*u^2*v^2+6*v^4 := by decide +kernel

theorem second_two_descent_odd : ∀ u v z : ZMod 8, u.val%2=1 →
    z^2≠ -u^4-8*u^2*v^2+32*v^4 := by decide +kernel

theorem second_two_descent_even : ∀ u v z : ZMod 8, v.val%2=1 →
    z^2≠ -u^4-2*u^2*v^2+2*v^4 := by decide +kernel

#print axioms no_rational_specialization
#print axioms subfield_descent
#print axioms trace_equation
#print axioms to_mordell
#print axioms first_two_descent
#print axioms second_two_descent_odd
#print axioms second_two_descent_even
end ThreeCubesResearch.QuarticSubfieldDescent
