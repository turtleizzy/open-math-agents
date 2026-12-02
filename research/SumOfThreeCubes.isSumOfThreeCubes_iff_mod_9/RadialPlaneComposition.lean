module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A homogeneous plane cut of the diagonal cubic restricts to an integral
binary cubic whose middle coefficients are divisible by three. Its normalized
Hessian detects all denominators when the normalized discriminant is squarefree. -/
namespace ThreeCubesResearch.RadialPlaneComposition

public structure Form (R : Type*) where
  A : R
  B : R
  C : R
  D : R

namespace Form
variable {R : Type*} [CommRing R]

public def eval (f : Form R) (u v : R) :=
  f.A*u^3+3*f.B*u^2*v+3*f.C*u*v^2+f.D*v^3

@[expose] public def hess (f : Form R) (u v : R) :=
  (f.B^2-f.A*f.C)*u^2+(f.B*f.C-f.A*f.D)*u*v+(f.C^2-f.B*f.D)*v^2

public def ordinate (f : Form R) (u v : R) :=
  (-f.A^2*f.D+2*f.A*f.B*f.C-f.B^3)*u^3+
    3*f.A*(f.C^2-f.B*f.D)*u^2*v+3*f.B*(f.C^2-f.B*f.D)*u*v^2+
    f.C*(f.C^2-f.B*f.D)*v^3

public def disc (f : Form R) :=
  f.A^2*f.D^2-6*f.A*f.B*f.C*f.D-3*f.B^2*f.C^2+4*f.A*f.C^3+4*f.B^3*f.D

public theorem quotient_equation (f : Form R) (u v : R) :
    (f.ordinate u v)^2+(f.A*f.D-f.B*f.C)*f.eval u v*f.ordinate u v =
    (f.hess u v)^3-(f.B^2-f.A*f.C)*(f.C^2-f.B*f.D)*(f.eval u v)^2 := by
  simp only [ordinate,eval,hess]
  ring

/-- Restrict the three-cube form to the plane spanned by two triples. -/
@[expose] public def restrict (a b c d e g : R) : Form R :=
  ⟨a^3+b^3+c^3,a^2*d+b^2*e+c^2*g,a*d^2+b*e^2+c*g^2,d^3+e^3+g^3⟩

public theorem restrict_eval (a b c d e g u v : R) :
    (restrict a b c d e g).eval u v=(a*u+d*v)^3+(b*u+e*v)^3+(c*u+g*v)^3 := by
  simp only [restrict,eval]
  ring

/-- The normalized discriminant expressed through the plane normal. -/
public theorem restrict_disc (a b c d e g : R) :
    let i := b*g-c*e
    let j := c*d-a*g
    let k := a*e-b*d
    (restrict a b c d e g).disc =
      (i^3+j^3+k^3)^2-4*(i^3*j^3+j^3*k^3+k^3*i^3) := by
  dsimp [restrict,disc]
  ring

private def along (f : Form R) (u v : R) : Form R :=
  ⟨f.eval u v,f.B*u^2+2*f.C*u*v+f.D*v^2,f.C*u+f.D*v,f.D⟩

private def swap (f : Form R) : Form R := ⟨f.D,f.C,f.B,f.A⟩

private theorem along_hess (f : Form R) (u v : R) :
    (f.along u v).B^2-(f.along u v).A*(f.along u v).C=u^2*f.hess u v := by
  simp only [along,eval,hess]
  ring

private theorem along_disc (f : Form R) (u v : R) :
    (f.along u v).disc=u^6*f.disc := by
  simp only [along,eval,disc]
  ring

private theorem big_discriminant {f : Form ℤ} {p : ℕ} (hp : p.Prime)
    (ha : (p:ℤ)^2∣f.A) (hh : (p:ℤ)∣f.B^2-f.A*f.C) : (p:ℤ)^2∣f.disc := by
  rcases f with ⟨A,B,C,D⟩
  change (p:ℤ)^2∣A at ha
  change (p:ℤ)∣B^2-A*C at hh
  obtain ⟨a,rfl⟩ := ha
  have div : (p:ℤ)∣B^2 := by
    have h1 : (p:ℤ)∣(p:ℤ)^2*a*C := ⟨(p:ℤ)*a*C,by ring⟩
    simpa using dvd_add hh h1
  obtain ⟨b,rfl⟩ := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow div
  refine ⟨(p:ℤ)^2*a^2*D^2-6*p*a*b*C*D-3*b^2*C^2+4*a*C^3+4*p*b^3*D,?_⟩
  dsimp [disc]
  ring

private theorem ordered (f : Form ℤ) {u v : ℤ} {p : ℕ} (hp : p.Prime)
    (hu : ¬(p:ℤ)∣u) (ha : (p:ℤ)^2∣f.eval u v)
    (hh : (p:ℤ)∣f.hess u v) : (p:ℤ)^2∣f.disc := by
  have hB : (p:ℤ)∣(f.along u v).B^2-(f.along u v).A*(f.along u v).C := by
    rw [along_hess]
    exact dvd_mul_of_dvd_right hh _
  have he : (p:ℤ)^2∣(f.along u v).disc := big_discriminant hp ha hB
  rw [along_disc] at he
  have co : p.Coprime u.natAbs := hp.coprime_iff_not_dvd.2
    (fun e => hu (Int.natAbs_dvd_natAbs.1 (by simpa using e)))
  apply Int.natAbs_dvd_natAbs.1
  have hn := Int.natAbs_dvd_natAbs.2 he
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hn ⊢
  exact (co.pow_left 2 |>.pow_right 6).dvd_of_dvd_mul_left hn

public theorem square_dvd_of_bad_hessian (f : Form ℤ) {u v : ℤ} {p : ℕ} (hp : p.Prime)
    (prim : ¬((p:ℤ)∣u ∧ (p:ℤ)∣v)) (ha : (p:ℤ)^2∣f.eval u v)
    (hh : (p:ℤ)∣f.hess u v) : (p:ℤ)^2∣f.disc := by
  by_cases hu : (p:ℤ)∣u
  · have hv := fun h => prim ⟨hu,h⟩
    have heval : f.swap.eval v u=f.eval u v := by simp [swap,eval]; ring
    have hhess : f.swap.hess v u=f.hess u v := by simp [swap,hess]; ring
    have hdisc : f.swap.disc=f.disc := by simp [swap,disc]; ring
    rw [← hdisc]
    exact ordered f.swap hp hv (heval ▸ ha) (hhess ▸ hh)
  · exact ordered f hp hu ha hh

private def change (f : Form R) (u v i j : R) : Form R :=
  ⟨f.eval u v,
    f.A*u^2*i+f.B*(u^2*j+2*u*i*v)+f.C*(2*u*v*j+i*v^2)+f.D*v^2*j,
    f.A*u*i^2+f.B*(i^2*v+2*i*u*j)+f.C*(2*i*j*v+u*j^2)+f.D*v*j^2,
    f.eval i j⟩

private theorem change_hess (f : Form R) (u v i j : R) :
    (f.change u v i j).B^2-(f.change u v i j).A*(f.change u v i j).C=
      (u*j-v*i)^2*f.hess u v := by
  dsimp [change,eval,hess]
  ring

private theorem change_disc (f : Form R) (u v i j : R) :
    (f.change u v i j).disc=(u*j-v*i)^6*f.disc := by
  dsimp [change,eval,disc]
  ring

private theorem common_square (f : Form ℤ) {d : ℤ} (ha : d^2∣f.A)
    (hh : d^2∣f.B^2-f.A*f.C) : d^2∣f.disc := by
  rcases f with ⟨A,B,C,D⟩
  change d^2∣A at ha
  change d^2∣B^2-A*C at hh
  obtain ⟨a,rfl⟩ := ha
  have hbb : d^2∣B^2 := by
    have e : d^2∣d^2*a*C := ⟨a*C,by ring⟩
    simpa using dvd_add hh e
  have hh' := Int.natAbs_dvd_natAbs.2 hbb
  simp only [Int.natAbs_pow] at hh'
  obtain ⟨b,rfl⟩ := Int.natAbs_dvd_natAbs.1 ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).1 hh')
  refine ⟨d^2*a^2*D^2-6*d*a*b*C*D-3*b^2*C^2+4*a*C^3+4*d*b^3*D,?_⟩
  dsimp [disc]
  ring

/-- For an integral quotient abscissa, even a nonsquarefree discriminant
bounds the denominator of every rational lift. -/
public theorem integral_lift_divides_disc (f : Form ℤ) {u v n d : ℤ}
    (val : f.eval u v=n*d^3) (hessInt : d^2∣f.hess u v)
    (prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → ¬((p:ℤ)∣u ∧ (p:ℤ)∣v)) :
    d^2∣f.disc := by
  let i := -Int.gcdB u v
  let j := Int.gcdA u v
  have det : u*j-v*i=(Int.gcd u v:ℤ) := by
    dsimp [i,j]
    rw [Int.gcd_eq_gcd_ab]
    ring
  have A : d^2∣(f.change u v i j).A := by
    change d^2∣f.eval u v
    rw [val]
    exact ⟨n*d,by ring⟩
  have B : d^2∣(f.change u v i j).B^2-(f.change u v i j).A*(f.change u v i j).C := by
    rw [change_hess]
    exact dvd_mul_of_dvd_right hessInt _
  have result := common_square _ A B
  rw [change_disc,det] at result
  have co : d.natAbs.Coprime (Int.gcd u v) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hg
    have div : (p:ℤ)∣(Int.gcd u v:ℤ) := Int.natCast_dvd_natCast.2 hg
    exact prim p hp (Int.natAbs_dvd_natAbs.1 (by simpa using hd))
      ⟨div.trans (Int.gcd_dvd_left _ _),div.trans (Int.gcd_dvd_right _ _)⟩
  have hn := Int.natAbs_dvd_natAbs.2 result
  apply Int.natAbs_dvd_natAbs.1
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hn ⊢
  exact (co.pow_left 2 |>.pow_right 6).dvd_of_dvd_mul_left hn

/-- The local condition only needs checking at denominator primes. -/
public theorem exact_denominator (f : Form ℤ) {u v n d : ℤ} (dp : 0<d)
    (val : f.eval u v=n*d^3)
    (prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → ¬((p:ℤ)∣u ∧ (p:ℤ)∣v))
    (good : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → ¬(p:ℤ)^2∣f.disc) :
    (((f.hess u v:ℤ):ℚ)/((d^2:ℤ):ℚ)).den=d.natAbs^2 := by
  have co : (f.hess u v).natAbs.Coprime d.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hH hD
    have pd : (p:ℤ)∣d := Int.natAbs_dvd_natAbs.1 (by simpa using hD)
    have ph : (p:ℤ)∣f.hess u v := Int.natAbs_dvd_natAbs.1 (by simpa using hH)
    have pv : (p:ℤ)^2∣f.eval u v := by
      obtain ⟨e,he⟩ := pd
      rw [val,he]
      exact ⟨n*(p:ℤ)*e^3,by ring⟩
    exact good p hp pd (f.square_dvd_of_bad_hessian hp (prim p hp pd) pv ph)
  have eq := Rat.den_div_eq_of_coprime (a:=f.hess u v) (b:=d^2)
    (pow_pos dp 2) (by simpa using co.pow_right 2)
  simpa using congrArg Int.natAbs eq

/-- On z=x+y, the indicated chord at target twenty cancels poles. -/
public theorem twenty_chord (u : ℚ) :
    32*((⟨0,1,-1,2⟩:Form ℚ).eval u ((13-3*u)/4)-20)=
      -3*(u-3)*(u-1)*(51*u-173) := by
  dsimp [eval]
  ring

private theorem no_square_156 (t : ℤ) : t^2≠156 := by
  have finite : ∀ x : ZMod 9, x^2≠156 := by decide +kernel
  intro h
  have z := congrArg (Int.castRingHom (ZMod 9)) h
  exact finite (t : ZMod 9) (by simpa using z)

/-- The radial plane z=x+y has no integral point at 244. -/
public theorem no_radial_244 (x y : ℤ) : x^3+y^3+(x+y)^3≠244 := by
  intro h
  let z := x+y
  let t := x-y
  have he : z*(3*t^2+5*z^2)=976 := by
    dsimp [z,t]
    linear_combination 4*h
  have zp : 0<z := by
    by_contra! zn
    have v : z*(3*t^2+5*z^2)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg zn (by positivity)
    omega
  have zb : z≤5 := by
    by_contra! hn
    have cub : (6:ℤ)^3≤z^3 := pow_le_pow_left₀ (by decide) hn 3
    nlinarith only [he,cub,mul_nonneg zp.le (sq_nonneg t)]
  have no := no_square_156 t
  interval_cases z <;> norm_num at he <;> omega

public theorem radial_244_witnesses :
    (26:ℤ)^3+(-25)^3+1^3=244*2^3 ∧ (26:ℤ)-25=1 ∧ ¬(2:ℤ)∣1 ∧
    (19:ℤ)^3+(-10)^3+9^3=244*3^3 ∧ (19:ℤ)-10=9 ∧ ¬(3:ℤ)∣19 ∧
    (⟨0,1,-1,2⟩:Form ℤ).disc=5 := by decide +kernel

end Form
end ThreeCubesResearch.RadialPlaneComposition
