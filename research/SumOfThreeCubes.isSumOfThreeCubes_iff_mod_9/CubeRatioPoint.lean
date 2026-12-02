import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ThreeCubesResearch.CubeRatioPoint

/-- These formulas take the triple of pair sums to the one obtained by
multiplication by three on the coordinate-sum cubic. -/
def H {R : Type*} [CommRing R] (u v w : R) :=
  (u-v)^2-(u-v)*(w-v)+(w-v)^2
def P {R : Type*} [CommRing R] (u v w : R) :=
  v*H u v w+(u-v)*(w-v)^2
def Q {R : Type*} [CommRing R] (u v w : R) :=
  v*H u v w+(u-v)^2*(w-v)
def scale {R : Type*} [CommRing R] (u v w : R) :=
  H u v w*P u v w*Q u v w

theorem pair_sum {R : Type*} [CommRing R] (u v w : R) :
    (P u v w)^3+(Q u v w)^3+u*v*w*(H u v w)^3=(u+v+w)*scale u v w := by
  unfold P Q scale H
  simp only [P,Q,H]
  ring

theorem pair_product {R : Type*} [CommRing R] (u v w : R) :
    (P u v w)^3*(Q u v w)^3*(u*v*w*(H u v w)^3)=u*v*w*(scale u v w)^3 := by
  unfold scale
  ring

private theorem sum_cubes {R : Type*} [CommRing R] {u v w a : R} (hs : u+v+w=2*a) :
    (a-u)^3+(a-v)^3+(a-w)^3=a^3-3*u*v*w := by
  linear_combination (-a^2+a*(u+v+w)-(u^2+v^2+w^2-u*v-v*w-w*u))*hs

/-- A denominator-free verification for all specializations, including the
formula at infinity. The first two new pair sums are cubes up to common scale. -/
theorem homogeneous_identity {R : Type*} [CommRing R] (x y z : R) :
    let a := x+y+z
    let u := y+z
    let v := x+z
    let w := x+y
    let d := scale u v w
    let u' := (P u v w)^3
    let v' := (Q u v w)^3
    let w' := u*v*w*(H u v w)^3
    (a*d-u')^3+(a*d-v')^3+(a*d-w')^3 = (x^3+y^3+z^3)*d^3 := by
  intro a u v w d u' v' w'
  have four : u+v+w=2*a := by dsimp [u,v,w,a]; ring
  have hs : u'+v'+w'=2*(a*d) := by
    rw [show u'+v'+w'=(u+v+w)*d from pair_sum _ _ _,four]
    ring
  have orig : x^3+y^3+z^3=a^3-3*u*v*w := by dsimp [a,u,v,w]; ring
  rw [sum_cubes hs,orig]
  have prod : u'*v'*w'=u*v*w*d^3 := pair_product _ _ _
  linear_combination -3*prod

/-- At 3, the three resolvent factors have the same finite valuation when the
pair sums are units, all agree modulo 3, and the first two agree modulo 9.
A common division therefore makes all three new pair sums 3-integral. -/
theorem three_units {u v w : ℤ} (hv : ¬3∣v) (ha9 : 9∣u-v) (hb3 : 3∣w-v)
    (nd : u≠v ∨ w≠v) :
    ∃ G h p q : ℤ, G≠0 ∧ ¬3∣h ∧ ¬3∣p ∧ ¬3∣q ∧
      H u v w=G*h ∧ P u v w=G*p ∧ Q u v w=G*q := by
  let A := u-v
  let B := w-v
  let g : ℤ := Int.gcd A B
  have hg : 0<Int.gcd A B := by
    by_contra! eq
    have hz := Int.gcd_eq_zero_iff.mp (by omega : Int.gcd A B=0)
    change u-v=0 ∧ w-v=0 at hz
    omega
  obtain ⟨a,b,hab,Ae,Be⟩ := Int.exists_gcd_one hg
  change A=a*g at Ae
  change B=b*g at Be
  have gn : g≠0 := by dsimp [g]; exact_mod_cast (Nat.ne_of_gt hg)
  have gd : 3∣g := Int.dvd_coe_gcd (dvd_trans (by decide : (3:ℤ)∣9) ha9) hb3
  let h := a^2-a*b+b^2
  have hH : H u v w=g^2*h := by
    change A^2-A*B+B^2=_
    rw [Ae,Be]; dsimp [h]; ring
  have hP : P u v w=g^2*(v*h+g*a*b^2) := by
    change v*H u v w+A*B^2=_
    rw [Ae,Be,hH]; ring
  have hQ : Q u v w=g^2*(v*h+g*a^2*b) := by
    change v*H u v w+A^2*B=_
    rw [Ae,Be,hH]; ring
  have prime : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.2 (by decide)
  have unit {k e : ℤ} (hk : ¬3∣k) (he : 3∣e) : ¬3∣v*k+e := by
    intro t
    exact (prime.not_dvd_mul hv hk) ((dvd_add_left he).mp t)
  by_cases h3 : 3∣h
  · have cap : ¬9∣h := by
      intro h9
      have table : ∀ x y : ZMod 9, x^2-x*y+y^2=0 → 3*x=0 ∧ 3*y=0 := by decide
      have zero : (h:ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd h 9).2 h9
      dsimp [h] at zero
      push_cast at zero
      obtain ⟨x,y⟩ := table a b zero
      have ad : 9∣3*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; exact x)
      have bd : 9∣3*b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; exact y)
      have both : (3:ℤ)∣(Int.gcd a b:ℤ) := Int.dvd_coe_gcd (by omega) (by omega)
      rw [hab] at both
      norm_num at both
    have an : ¬3∣a := by
      intro ad
      have hz : (h:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h3
      have az := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).2 ad
      dsimp [h] at hz
      push_cast at hz
      simp [az] at hz
      have bd := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hz
      have both : (3:ℤ)∣(Int.gcd a b:ℤ) := Int.dvd_coe_gcd ad bd
      rw [hab] at both
      norm_num at both
    obtain ⟨h1,he⟩ := h3
    obtain ⟨g1,ge⟩ := gd
    have h1n : ¬3∣h1 := by omega
    have g1d : 3∣g1 := by
      change 9∣A at ha9
      rw [Ae,ge] at ha9
      have step : 3∣a*g1 := by
        obtain ⟨l,hl⟩ := ha9
        exact ⟨l,by linarith only [show 3*(a*g1)=3*(3*l) by linear_combination hl]⟩
      exact (prime.dvd_mul.mp step).resolve_left an
    refine ⟨3*g^2,h1,v*h1+g1*a*b^2,v*h1+g1*a^2*b,by positivity,h1n,?_,?_,?_,?_,?_⟩
    · exact unit h1n ((g1d.mul_right _).mul_right _)
    · exact unit h1n ((g1d.mul_right _).mul_right _)
    · rw [hH,he]; ring
    · rw [hP,he,ge]; ring
    · rw [hQ,he,ge]; ring
  · exact ⟨g^2,h,v*h+g*a*b^2,v*h+g*a^2*b,pow_ne_zero _ gn,h3,
      unit h3 ((gd.mul_right _).mul_right _),unit h3 ((gd.mul_right _).mul_right _),hH,hP,hQ⟩

/-- A primitive rational representation of 114 integral at 2, 3, 7 and 19,
with a cube ratio between two of the pair sums. -/
theorem example_114 :
    let x : ℤ := 723543347038980005
    let y : ℤ := 1661900302050429293
    let z : ℤ := 3792989378535166082
    let d : ℤ := 805308578386963885
    x^3+y^3+z^3=114*d^3 ∧ Int.gcd d 798=1 ∧
      (y+z)*1652983^3=(x+z)*1760335^3 := by decide

#print axioms example_114
#print axioms three_units
#print axioms homogeneous_identity


private theorem flex {F : Type*} [Field F] {x y z : F}
    (ha : x+y+z=0) (zero : (y+z)*(x+z)*(x+y)=0)
    (primitive : x≠0 ∨ y≠0 ∨ z≠0) : P (y+z) (x+z) (x+y)≠0 := by
  rcases mul_eq_zero.mp zero with h|h
  · rcases mul_eq_zero.mp h with e|e
    · have ex : x=0 := by linear_combination ha-e
      have ez : z= -y := by linear_combination e
      rw [ex,ez] at primitive ⊢
      simp only [ne_eq,not_true_eq_false,false_or,neg_eq_zero,or_self] at primitive
      convert pow_ne_zero 3 primitive using 1; unfold P H; ring
    · have ey : y=0 := by linear_combination ha-e
      have ez : z= -x := by linear_combination e
      rw [ey,ez] at primitive ⊢
      simp only [ne_eq,not_true_eq_false,false_or,neg_eq_zero,or_self] at primitive
      convert (neg_ne_zero.mpr (pow_ne_zero 3 primitive)) using 1; unfold P H; ring
  · have ez : z=0 := by linear_combination ha-h
    have ey : y= -x := by linear_combination h
    rw [ez,ey] at primitive ⊢
    simp only [ne_eq,not_true_eq_false,or_false,neg_eq_zero,or_self] at primitive
    convert pow_ne_zero 3 primitive using 1; unfold P H; ring

private theorem no_common_prime {n a x y z d : ℤ} {p : ℕ} (prime : p.Prime)
    (sum : a=x+y+z) (pt : x^3+y^3+z^3=n*d^3)
    (pa : (p:ℤ)∣a) (pd : (p:ℤ)∣d)
    (prim : ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y ∨ ¬(p:ℤ)∣z) :
    ¬(p:ℤ)∣P (y+z) (x+z) (x+y) := by
  let : Fact p.Prime := ⟨prime⟩
  let k := (y+z)*(x+z)*(x+y)
  have eq : 3*k=a^3-n*d^3 := by rw [sum]; dsimp [k]; linear_combination -pt
  obtain ⟨l,el⟩ := pa
  obtain ⟨m,em⟩ := pd
  have p2 : (p:ℤ)^2∣3*k := ⟨p*(l^3-n*m^3),by rw [eq,el,em]; ring⟩
  have ip : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using prime)
  have pk : (p:ℤ)∣k := by
    by_cases three : p=3
    · subst p; obtain ⟨t,et⟩ := p2; exact ⟨t,by norm_num at et ⊢; omega⟩
    · have pn : ¬(p:ℤ)∣3 := by
        intro dv
        have h : p∣3 := by exact_mod_cast dv
        exact three ((Nat.prime_dvd_prime_iff_eq prime (by decide)).1 h)
      exact (ip.dvd_mul.mp ((dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans p2)).resolve_left pn
  have za : (x:ZMod p)+y+z=0 := by
    exact_mod_cast (show ((x+y+z:ℤ):ZMod p)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (sum ▸ (show (p:ℤ)∣a from ⟨l,el⟩)))
  have zk : ((y:ZMod p)+z)*(x+z)*(x+y)=0 := by
    exact_mod_cast (show (k:ZMod p)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 pk)
  have nz : (x:ZMod p)≠0 ∨ (y:ZMod p)≠0 ∨ (z:ZMod p)≠0 := by
    simpa only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] using prim
  have nzP := flex za zk nz
  intro hp
  apply nzP
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp
  simp only [P,H] at hz ⊢
  push_cast at hz
  exact hz

/-- Every common content of the four homogeneous output coordinates divides
the scale factor itself. In particular, dividing the output denominator by
its content preserves every prime power of the original primitive denominator. -/
theorem content_dvd_scale {n x y z d g : ℤ}
    (pt : x^3+y^3+z^3=n*d^3)
    (prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y ∨ ¬(p:ℤ)∣z)
    (dx : g∣(x+y+z)*scale (y+z) (x+z) (x+y)-(P (y+z) (x+z) (x+y))^3)
    (dy : g∣(x+y+z)*scale (y+z) (x+z) (x+y)-(Q (y+z) (x+z) (x+y))^3)
    (dz : g∣(x+y+z)*scale (y+z) (x+z) (x+y)-(y+z)*(x+z)*(x+y)*(H (y+z) (x+z) (x+y))^3)
    (dd : g∣d*scale (y+z) (x+z) (x+y)) : g∣scale (y+z) (x+z) (x+y) := by
  let a := x+y+z
  let u := y+z
  let v := x+z
  let w := x+y
  let e := scale u v w
  change g∣a*e-(P u v w)^3 at dx
  change g∣a*e-(Q u v w)^3 at dy
  change g∣a*e-u*v*w*(H u v w)^3 at dz
  change g∣d*e at dd
  change g∣e
  have s : u+v+w=2*a := by dsimp [u,v,w,a]; ring
  have ds : g∣a*e := by
    have eq := pair_sum u v w
    change _=(u+v+w)*e at eq
    rw [s] at eq
    have value : (a*e-(P u v w)^3)+(a*e-(Q u v w)^3)+(a*e-u*v*w*(H u v w)^3)=a*e := by
      linear_combination -eq
    rw [←value]
    exact dvd_add (dvd_add dx dy) dz
  let j : ℤ := Int.gcd a d
  have dj : g∣e*j := by
    have ej : j=a*a.gcdA d+d*a.gcdB d := Int.gcd_eq_gcd_ab _ _
    rw [ej,mul_add]
    apply dvd_add
    · convert ds.mul_right (a.gcdA d) using 1; ring
    · convert dd.mul_right (a.gcdB d) using 1; ring
  apply Int.dvd_of_dvd_mul_left_of_gcd_one dj
  by_contra hj
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hj
  have hpg' : (p:ℤ)∣(Int.gcd g j:ℤ) := by exact_mod_cast hpg
  have pg := hpg'.trans (Int.gcd_dvd_left g j)
  have pj := hpg'.trans (Int.gcd_dvd_right g j)
  have pa := pj.trans (Int.gcd_dvd_left a d)
  have pd := pj.trans (Int.gcd_dvd_right a d)
  apply no_common_prime hp (a:=a) rfl pt pa pd (prim p hp pd)
  have dp : (p:ℤ)∣(P u v w)^3 :=
    (dvd_sub_right (pa.mul_right e)).1 (pg.trans dx)
  exact (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).dvd_of_dvd_pow dp

#print axioms content_dvd_scale


end ThreeCubesResearch.CubeRatioPoint
