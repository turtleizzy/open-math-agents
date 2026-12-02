import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.Polynomial.Content

/-! The denominator of the third secant intersection and the integer
content governing cancellation on a line. -/

namespace ThreeCubesResearch.CubeDescentFamily

open Polynomial

abbrev Vector := Fin 3 → ℤ

def total (direction : Vector) := direction 0^3+direction 1^3+direction 2^3

def polar (base direction : Vector) :=
  base 0^2*direction 0+base 1^2*direction 1+base 2^2*direction 2

def PrimitiveDirection (direction : Vector) : Prop :=
  ∃ a b c : ℤ, a*direction 0+b*direction 1+c*direction 2=1

def AffineIntegral (base direction : Vector) (r s : ℤ) : Prop :=
  ∀ j, s ∣ s*base j+r*direction j

theorem integral_parameter_iff {U V : Vector} {r s : ℤ} (hV : PrimitiveDirection V)
    (h : IsCoprime s r) : AffineIntegral U V r s ↔ IsUnit s := by
  refine ⟨fun all => ?_,fun hu _ => hu.dvd⟩
  obtain ⟨a,b,c,he⟩ := hV
  have each (j : Fin 3) : s ∣ V j := h.dvd_of_dvd_mul_left
    ((dvd_add_right (dvd_mul_right s (U j))).mp (all j))
  apply isUnit_iff_dvd_one.mpr
  rw [← he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (each 0) _) (dvd_mul_of_dvd_right (each 1) _))
    (dvd_mul_of_dvd_right (each 2) _)

noncomputable def linePolynomial (n : ℤ) (base direction : Vector) : ℤ[X] :=
  C (total direction)*X^3+C (3*polar direction base)*X^2+
    C (3*polar base direction)*X+C (total base-n)

private theorem linear_primitive {s t : ℤ} (h : IsCoprime s t) : (C s*X+C t).IsPrimitive := by
  intro z hz
  have hc := (C_dvd_iff_dvd_coeff z _).mp hz
  have h0 : z ∣ t := by simpa using hc 0
  have h1 : z ∣ s := by simpa only [coeff_add,coeff_C_mul,coeff_X,coeff_C,↓reduceIte,
    Nat.reduceEqDiff,mul_one,add_zero] using hc 1
  exact h.isRelPrime h1 h0

theorem third_denominator (n : ℤ) (base direction : Vector) {x d y e l k : ℤ}
    (hx : IsCoprime d x) (hy : IsCoprime e y) (hF : total direction ≠ 0)
    (hl : total direction=d*e*l)
    (hfact : linePolynomial n base direction=(C d*X+C (-x))*(C e*X+C (-y))*(C l*X+C k)) :
    ∃ r s : ℤ, IsCoprime s r ∧ s≠0 ∧ l*r+k*s=0 ∧
      |total direction| = |d*e*s| * (linePolynomial n base direction).content := by
  have hl0 : l≠0 := fun h => hF (by simpa [h] using hl)
  let g : ℤ := Int.gcd l k
  let s := l/g
  let t := k/g
  have hsg : s*g=l := Int.ediv_mul_cancel (Int.gcd_dvd_left l k)
  have htg : t*g=k := Int.ediv_mul_cancel (Int.gcd_dvd_right l k)
  have hs : IsCoprime s t := Int.isCoprime_iff_gcd_eq_one.2
    (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left hl0)
  have hpoly : linePolynomial n base direction =
      C g *((C d*X+C (-x))*(C e*X+C (-y))*(C s*X+C t)) := by
    rw [hfact,← hsg,← htg,map_mul,map_mul]
    ring
  have hcont : (linePolynomial n base direction).content=g := by
    have hprim := ((linear_primitive hx.neg_right).mul (linear_primitive hy.neg_right)).mul (linear_primitive hs)
    rw [hpoly,content_C_mul,hprim.content_eq_one,mul_one]
    exact Int.normalize_coe_nat _
  refine ⟨-t,s,?_,Int.ediv_gcd_ne_zero_of_ne_zero_left k hl0,?_,?_⟩
  · exact hs.neg_right
  · rw [← hsg,← htg]; ring
  · rw [hl,← hsg,hcont,abs_mul,abs_mul s,abs_mul (d*e)]
    have hg : 0≤g := Int.natCast_nonneg _
    rw [abs_of_nonneg hg]; ring

theorem content_support (n : ℤ) (base direction : Vector) :
    (linePolynomial n base direction).content ∣ 3*n*direction 0*direction 1*direction 2 := by
  let g := (linePolynomial n base direction).content
  have h0 : g ∣ total base-n := by simpa [g,linePolynomial] using
    (content_dvd_coeff (p:=linePolynomial n base direction) 0)
  have h1 : g ∣ 3*polar base direction := by simpa only [g,linePolynomial,coeff_add,coeff_C_mul,
      coeff_X_pow,coeff_X,coeff_C,↓reduceIte,Nat.reduceEqDiff,mul_zero,mul_one,zero_add,add_zero] using
    (content_dvd_coeff (p:=linePolynomial n base direction) 1)
  have h2 : g ∣ 3*polar direction base := by simpa only [g,linePolynomial,coeff_add,coeff_C_mul,
      coeff_X_pow,coeff_X,coeff_C,↓reduceIte,Nat.reduceEqDiff,mul_zero,mul_one,zero_add,add_zero] using
    (content_dvd_coeff (p:=linePolynomial n base direction) 2)
  have h3 : g ∣ total direction := by simpa only [g,linePolynomial,coeff_add,coeff_C_mul,
      coeff_X_pow,coeff_X,coeff_C,↓reduceIte,Nat.reduceEqDiff,mul_zero,mul_one,zero_add,add_zero] using
    (content_dvd_coeff (p:=linePolynomial n base direction) 3)
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  obtain ⟨d,hd⟩ := h3
  let U := base
  let V := direction
  let cross := U 0*V 1*V 2+U 1*V 0*V 2+U 2*V 0*V 1
  let cross' := U 0*U 1*V 2+U 0*U 2*V 1+U 1*U 2*V 0
  refine ⟨cross*b-cross'*c+3*U 0*U 1*U 2*d-3*V 0*V 1*V 2*a,?_⟩
  change 3*n*direction 0*direction 1*direction 2=g*_
  unfold cross cross' U V total polar at *
  linear_combination (base 0*direction 1*direction 2+base 1*direction 0*direction 2+
    base 2*direction 0*direction 1)*hb-(base 0*base 1*direction 2+base 0*base 2*direction 1+
      base 1*base 2*direction 0)*hc+3*base 0*base 1*base 2*hd-3*direction 0*direction 1*direction 2*ha

theorem integral_line_of_coprime_denominators (P Q : Vector) {d e : ℤ}
    (hde : IsCoprime d e) {i j k : Fin 3}
    (hdP : IsCoprime d (P i)) (heQ : IsCoprime e (Q j)) (hne : e*P k-d*Q k≠0) :
    ∃ (U V : Vector) (x y : ℤ), PrimitiveDirection V ∧ IsCoprime d x ∧ IsCoprime e y ∧ d*y-x*e≠0 ∧
      (∀ j, P j=d*U j+x*V j) ∧ (∀ j, Q j=e*U j+y*V j) := by
  obtain ⟨a,b,h⟩ := hde
  let V (j : Fin 3) := e*P j-d*Q j
  let U (j : Fin 3) := a*P j+b*Q j
  let g : ℤ := Int.gcd (V 0) (Int.gcd (V 1) (V 2))
  have div (j : Fin 3) : g ∣ V j := by
    fin_cases j
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
  choose W hw using div
  have hP (j : Fin 3) : P j=d*U j+(b*g)*W j := by
    dsimp [U]; rw [mul_assoc b,← hw]; dsimp [V]; linear_combination -(P j)*h
  have hQ (j : Fin 3) : Q j=e*U j+(-a*g)*W j := by
    dsimp [U]; rw [mul_assoc (-a),← hw]; dsimp [V]; linear_combination -(Q j)*h
  obtain ⟨r,s,hrs⟩ := hdP
  obtain ⟨t,z,htz⟩ := heQ
  have hg : g≠0 := by intro eg; exact hne (by simpa [eg,V] using hw k)
  let c : ℤ := Int.gcd (V 1) (V 2)
  let c0 := Int.gcdA (V 0) c
  let c12 := Int.gcdB (V 0) c
  let c1 := Int.gcdA (V 1) (V 2)
  let c2 := Int.gcdB (V 1) (V 2)
  have hfirst : g=V 0*c0+c*c12 := Int.gcd_eq_gcd_ab _ _
  have hsecond : c=V 1*c1+V 2*c2 := Int.gcd_eq_gcd_ab _ _
  have primitive : PrimitiveDirection W := by
    refine ⟨c0,c1*c12,c2*c12,?_⟩
    apply mul_left_cancel₀ hg
    linear_combination -hfirst-c12*hsecond-c0*hw 0-(c1*c12)*hw 1-(c2*c12)*hw 2
  refine ⟨U,W,b*g,-a*g,primitive,⟨r+s*U i,s*W i,?_⟩,⟨t+z*U j,z*W j,?_⟩,?_,hP,hQ⟩
  · linear_combination hrs-s*hP i
  · linear_combination htz-z*hQ j
  · intro ez; apply hg; linear_combination -ez-g*h

theorem cube_mod_content_factor (n : ℤ) (base direction : Vector) {m : ℤ}
    (hm : m ∣ (linePolynomial n base direction).content)
    (hc : IsCoprime m (3*n*direction 0*direction 1)) :
    m ∣ direction 2 ∧ m ∣ n-base 2^3 := by
  let U := base
  let V := direction
  have h3m : IsCoprime m 3 := hc.of_mul_right_left.of_mul_right_left.of_mul_right_left
  have hV := hc.of_mul_right_left.of_mul_right_right.mul_right hc.of_mul_right_right
  have hz : m ∣ V 2 := hc.dvd_of_dvd_mul_left (hm.trans (content_support n base direction))
  have h0 := hm.trans (content_dvd_coeff (p:=linePolynomial n base direction) 0)
  have h1 := hm.trans (content_dvd_coeff (p:=linePolynomial n base direction) 1)
  have h2 := hm.trans (content_dvd_coeff (p:=linePolynomial n base direction) 2)
  simp only [linePolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,↓reduceIte,
    Nat.reduceEqDiff,mul_zero,mul_one,zero_add,add_zero] at h0 h1 h2
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h3m.dvd_of_dvd_mul_left h1
  obtain ⟨c,hc'⟩ := h3m.dvd_of_dvd_mul_left h2
  refine ⟨hz,hV.dvd_of_dvd_mul_left ?_⟩
  obtain ⟨d,hd⟩ := hz
  let mix1 := U 0*V 1+U 1*V 0
  let mix2 := U 0*U 1
  refine ⟨mix1*(b-U 2^2*d)-mix2*(c-U 2*V 2*d)-V 0*V 1*a,?_⟩
  dsimp [mix1,mix2,U,V] at *
  unfold total polar at *
  linear_combination (base 0*direction 1+base 1*direction 0)*hb-(base 0*base 1)*hc'-
    (direction 0*direction 1)*ha-(base 0*direction 1+base 1*direction 0)*base 2^2*hd+
    base 0*base 1*base 2*direction 2*hd

def clearedLine (base direction : Vector) (r s : ℤ) : Vector :=
  fun j => s*base j+r*direction j

private theorem quadratic_factor {a b c t s : ℤ} (hs : s≠0) (ht : IsCoprime s t)
    (hr : a*t^2+b*t*s+c*s^2=0) :
    ∃ l k : ℤ, a=s*l ∧ b=s*k-t*l ∧ c= -t*k := by
  obtain ⟨l,hl⟩ := ht.pow_right.dvd_of_dvd_mul_right
    (show s ∣ a*t^2 from ⟨-b*t-c*s,by linear_combination hr⟩)
  rw [hl] at hr
  have hh : (b+t*l)*t+c*s=0 := by apply mul_left_cancel₀ hs; linear_combination hr
  obtain ⟨k,hk⟩ := ht.dvd_of_dvd_mul_right (show s ∣ (b+t*l)*t from ⟨-c,by linear_combination hh⟩)
  refine ⟨l,k,hl,by linear_combination hk,?_⟩
  apply mul_left_cancel₀ hs
  linear_combination hh-t*hk

private theorem cubic_factor {a b c f t s : ℤ} (hs : s≠0) (ht : IsCoprime s t)
    (hr : a*t^3+b*t^2*s+c*t*s^2+f*s^3=0) :
    ∃ A B C : ℤ, a=s*A ∧ b=s*B-t*A ∧ c=s*C-t*B ∧ f= -t*C := by
  obtain ⟨A,hA⟩ := ht.pow_right.dvd_of_dvd_mul_right
    (show s ∣ a*t^3 from ⟨-b*t^2-c*t*s-f*s^2,by linear_combination hr⟩)
  rw [hA] at hr
  have hq : (b+t*A)*t^2+c*t*s+f*s^2=0 := by apply mul_left_cancel₀ hs; linear_combination hr
  obtain ⟨B,C,hB,hC,hf⟩ := quadratic_factor hs ht hq
  exact ⟨A,B,C,hA,by linear_combination hB,hC,hf⟩

theorem secant (n : ℤ) (U V : Vector) {d e x y : ℤ} (hd : d≠0) (he : e≠0)
    (hx : IsCoprime d x) (hy : IsCoprime e y) (hne : d*y-x*e≠0)
    (hV : total V≠0) (hP : total (clearedLine U V x d)=n*d^3)
    (hQ : total (clearedLine U V y e)=n*e^3) :
    ∃ r s : ℤ, IsCoprime s r ∧ s≠0 ∧ total (clearedLine U V r s)=n*s^3 ∧
      |total V| = |d*e*s| * (linePolynomial n U V).content := by
  let a := total V
  let b := 3*polar V U
  let c := 3*polar U V
  let f := total U-n
  have expand (r s : ℤ) : total (clearedLine U V r s)-n*s^3=
      a*r^3+b*r^2*s+c*r*s^2+f*s^3 := by dsimp [a,b,c,f,total,clearedLine,polar]; ring
  obtain ⟨A,B,C,z3,z2,z1,z0⟩ := cubic_factor hd hx
    (show a*x^3+b*x^2*d+c*x*d^2+f*d^3=0 by rw [← expand,hP,sub_self])
  have hQ' : (d*y-x*e)*(A*y^2+B*y*e+C*e^2)=0 := by
    have h : a*y^3+b*y^2*e+c*y*e^2+f*e^3=0 := by rw [← expand,hQ,sub_self]
    rw [z3,z2,z1,z0] at h; linear_combination h
  obtain ⟨l,k,q2,q1,q0⟩ := quadratic_factor he hy ((mul_eq_zero.mp hQ').resolve_left hne)
  have hl : a=d*e*l := by rw [z3,q2]; ring
  have fac : linePolynomial n U V = (Polynomial.C d*X+Polynomial.C (-x))*(Polynomial.C e*X+Polynomial.C (-y))*(Polynomial.C l*X+Polynomial.C k) := by
    change Polynomial.C a*X^3+Polynomial.C b*X^2+Polynomial.C c*X+Polynomial.C f=_
    rw [z3,z2,z1,z0,q2,q1,q0]
    simp only [map_mul,map_sub,map_neg]; ring
  obtain ⟨r,s,hcop,hs,hr,hden⟩ := third_denominator n U V hx hy hV hl fac
  refine ⟨r,s,hcop,hs,sub_eq_zero.mp ?_,hden⟩
  rw [expand,z3,z2,z1,z0,q2,q1,q0]
  linear_combination (d*r-x*s)*(e*r-y*s)*hr

end ThreeCubesResearch.CubeDescentFamily
