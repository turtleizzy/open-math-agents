import Mathlib

/-! Boundary contacts of the Fermat cubic viewed from an integer three-cube point. -/
namespace ThreeCubesResearch.RamifiedBoundaryTangents

open Polynomial

def lead {R : Type*} [CommRing R] (a b : R) : R := a*(a^2+3*b^2)

def contact {R : Type*} [CommRing R] (a b c s : R) : R :=
  lead a b*s^6 + 12*b^2*c*s^4 - 8*b^3*s^3 - 12*a*c^2*s^2 +
    24*a*b*c*s + 4*(a^3+4*c^3)

def recoveryCoeff {R : Type*} [CommRing R] (a b c s : R) : R :=
  (a^2+2*b^2)*s^2-2*a*c

def recoveryConst {R : Type*} [CommRing R] (a b c s : R) : R :=
  2*a^2+a*b*s^3+4*b*c*s

variable {R : Type*} [CommRing R]

theorem boundary_equations (x y z u v : R) :
    (u+v)^3+3*(u+v)*(u-v)^2+4=4*(u^3+v^3+1) ∧
    (x+y)*((u+v)^2+(u-v)^2)+2*(x-y)*(u+v)*(u-v)+4*z=4*(x*u^2+y*v^2+z) := by
  constructor <;> ring

theorem linear_recovery (a b c s t : R) :
    a^2*(t^3+3*t*s^2+4)-(a*t-2*b*s)*(a*(t^2+s^2)+2*b*t*s+4*c) =
      2*(recoveryCoeff a b c s*t+recoveryConst a b c s) := by
  unfold recoveryCoeff recoveryConst
  ring

theorem contact_elimination (a b c s t : R) :
    let e := recoveryCoeff a b c s
    let j := recoveryConst a b c s
    a^2*contact a b c s = e^2*(a*(t^2+s^2)+2*b*t*s+4*c) +
      (j+e*t)*(a*(j-e*t)-2*b*s*e) := by
  dsimp [recoveryCoeff,recoveryConst,contact,lead]
  ring

theorem contact_zero {K : Type*} [Field K] [CharZero K] (a b c s t : K) (ha : a ≠ 0)
    (hf : t^3+3*t*s^2+4=0) (hg : a*(t^2+s^2)+2*b*t*s+4*c=0) : contact a b c s=0 := by
  have hr := linear_recovery a b c s t
  rw [hf,hg] at hr
  have hlin : recoveryConst a b c s + recoveryCoeff a b c s*t = 0 := by
    linear_combination -hr/2
  have he := contact_elimination a b c s t
  dsimp only at he
  rw [hg,hlin] at he
  simpa [ha] using he

/- Coefficient congruences for the nonmonic sextic, before division by its unit lead. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hard_coefficients : ∀ x y z : ZMod 9,
    x^3+y^3+z^3=3 ∨ x^3+y^3+z^3=6 →
    let a := x+y
    let b := x-y
    let l := lead a b
    IsUnit l ∧ 12*b^2*z=0 ∧ (-8)*b^3=0 ∧ (-12)*a*z^2=(-3)*l ∧
      24*a*b*z=0 ∧ 4*(a^3+4*z^3)=6*l := by decide +kernel

/-- The monic integral polynomial for the scaled contact coordinate `lead a b * s`. -/
noncomputable def monicContact (a b c : ℤ) : ℤ[X] :=
  let l := lead a b
  monomial 6 1 + monomial 4 (12*b^2*c*l) + monomial 3 ((-8)*b^3*l^2) +
    monomial 2 ((-12)*a*c^2*l^3) + monomial 1 (24*a*b*c*l^4) + monomial 0 (4*(a^3+4*c^3)*l^5)

theorem scaled_eval (a b c s : ℤ) :
    (monicContact a b c).eval (lead a b*s)=(lead a b)^5*contact a b c s := by
  simp [monicContact, contact, eval_monomial]
  ring

theorem monic_coeff (a b c : ℤ) (k : ℕ) :
    (monicContact a b c).coeff k =
      (if 6=k then 1 else 0) + (if 4=k then 12*b^2*c*lead a b else 0) +
      (if 3=k then (-8)*b^3*(lead a b)^2 else 0) +
      (if 2=k then (-12)*a*c^2*(lead a b)^3 else 0) +
      (if 1=k then 24*a*b*c*(lead a b)^4 else 0) +
      (if 0=k then 4*(a^3+4*c^3)*(lead a b)^5 else 0) := by
  simp only [monicContact,coeff_add,coeff_monomial]

theorem monic_degree (a b c : ℤ) : (monicContact a b c).natDegree=6 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [monic_coeff,show 6 ≠ k by omega,show 4 ≠ k by omega,
      show 3 ≠ k by omega,show 2 ≠ k by omega,show 1 ≠ k by omega,show 0 ≠ k by omega]
  · apply le_natDegree_of_ne_zero
    norm_num [monic_coeff]

theorem monic_leading (a b c : ℤ) : (monicContact a b c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 6 (monic_degree a b c).le
  norm_num [monic_coeff]

/- At a hard level the monic sextic has Eisenstein constant term also after scaling. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem scaled_constant_mod_nine : ∀ x y z : ZMod 9,
    x^3+y^3+z^3=3 ∨ x^3+y^3+z^3=6 →
    4*((x+y)^3+4*z^3)*(lead (x+y) (x-y))^5=6 := by decide +kernel

/-- Integral coefficients for the scaled sextic. -/
theorem eisenstein {x y z : ℤ}
    (hard : ((x:ZMod 9)^3+(y:ZMod 9)^3+(z:ZMod 9)^3=3) ∨
      ((x:ZMod 9)^3+(y:ZMod 9)^3+(z:ZMod 9)^3=6)) :
    (monicContact (x+y) (x-y) z).IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
  have hc := scaled_constant_mod_nine (x:ZMod 9) y z hard
  have hb9 := (hard_coefficients (x:ZMod 9) y z hard).2.2.1
  have t9 : (9:ℤ) ∣ -8*(x-y)^3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hb9)
  have tb : (3:ℤ) ∣ -8*(x-y)^3 := dvd_trans (by norm_num : (3:ℤ) ∣ 9) t9
  have h0 : (4*((x+y)^3+4*z^3)*(lead (x+y) (x-y))^5 : ℤ) % 9 = 6 := by
    have dv : (9:ℤ) ∣ 4*((x+y)^3+4*z^3)*(lead (x+y) (x-y))^5-6 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by
        simp only [lead] at hc ⊢
        push_cast
        exact sub_eq_zero.mpr hc)
    omega
  have prime : (Ideal.span {(3:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
  apply (monic_leading ..).isEisensteinAt_of_mem_of_notMem prime.ne_top
  · intro i hi
    rw [monic_degree] at hi
    rw [Ideal.mem_span_singleton]
    obtain ⟨w, hw⟩ := tb
    interval_cases i <;> norm_num [monic_coeff] <;> first
      | omega
      | (use 8*(x+y)*(x-y)*z*(lead (x+y) (x-y))^4; ring1)
      | (use w*(lead (x+y) (x-y))^2; linear_combination (lead (x+y) (x-y))^2 * hw)
      | (use -w*(lead (x+y) (x-y))^2; linear_combination -(lead (x+y) (x-y))^2 * hw)
      | (use 4*(x+y)*z^2*(lead (x+y) (x-y))^3; ring1)
      | (use 4*(x-y)^2*z*lead (x+y) (x-y); ring1)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [monic_coeff]
    omega

theorem irreducible_over_rationals {x y z : ℤ}
    (hard : ((x:ZMod 9)^3+(y:ZMod 9)^3+(z:ZMod 9)^3=3) ∨
      ((x:ZMod 9)^3+(y:ZMod 9)^3+(z:ZMod 9)^3=6)) :
    Irreducible ((monicContact (x+y) (x-y) z).map (Int.castRingHom ℚ)) := by
  have prim := (monic_leading (x+y) (x-y) z).isPrimitive
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp
  apply (eisenstein hard).irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)) prim
  rw [monic_degree]
  decide

/-- When the denominator contains three, the reduced primitive numerators
consist of zero and two opposite units, in some order. -/
theorem pole_residues : ∀ x y z : ZMod 9, x^3+y^3+z^3=0 →
    (3*x ≠ 0 ∨ 3*y ≠ 0 ∨ 3*z ≠ 0) →
    (3*z=0 ∧ 3*(x+y)=0 ∧ 3*(x-y)≠0) ∨
    (3*x=0 ∧ 3*(y+z)=0 ∧ 3*(y-z)≠0) ∨
    (3*y=0 ∧ 3*(z+x)=0 ∧ 3*(z-x)≠0) := by decide +kernel

/-- Use the fractional linear change `s = T/(T+1)` to see both cubic factors. -/
theorem pole_contact_factors (b t : R) :
    lead 0 b*t^6 + 12*b^2*0*t^4*(t+1)^2 - 8*b^3*t^3*(t+1)^3 -
      12*0*0^2*t^2*(t+1)^4 + 24*0*b*0*t*(t+1)^5 +
      4*(0^3+4*0^3)*(t+1)^6 = (-8)*b^3*t^3*(t+1)^3 := by
  simp [lead]

theorem pole_coprime_cubics : IsCoprime ((X : (ZMod 3)[X])^3) ((X+1)^3) := by
  have h : IsCoprime (X : (ZMod 3)[X]) (X+1) := ⟨-1,1,by ring⟩
  exact (h.pow_left (m:=3)).pow_right

theorem cubic_extension_even {K : Type*} [Field K] [CharZero K] (u a : K) (hu : u^3=2) :
    (a+1)^3+(a-1)^3+(-u*a)^3=6*a ∧ (a+1)+(a-1)+u^2*(-u*a)=0 := by
  constructor
  · linear_combination -a^3 * hu
  · linear_combination -a * hu

theorem cubic_extension_odd {K : Type*} [Field K] [CharZero K] (u k : K) (hu : u^3=2) :
    ((k+1)/u)^3+((k-1)/u)^3+(-k)^3=3*k ∧ (k+1)/u+(k-1)/u+u^2*(-k)=0 := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  constructor
  · rw [div_pow,div_pow,hu]
    ring
  · field_simp
    linear_combination -k*hu

end ThreeCubesResearch.RamifiedBoundaryTangents
