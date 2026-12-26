import PairSumFibers

/-! Poles of a Fermat pair have a local half at all odd primes, also at bad
reduction. At two the same is true for poles of order at least two.
We give a Hensel lift in the reciprocal of the first coordinate. -/
namespace ThreeCubesResearch.LocalHalf
open Polynomial

/-- The third intersection with the tangent at (a,b). This is minus
twice the point for the usual flex origin. -/
def Tangent {F : Type*} [Field F] (D x y : F) : Prop :=
  ∃ a b : F, a^3+b^3=D ∧ a^3≠b^3 ∧
    x*(a^3-b^3)=a*(a^3+2*b^3) ∧ y*(a^3-b^3)= -b*(2*a^3+b^3)

theorem reciprocal {F : Type*} [Field F] [CharZero F] {D x y u : F}
    (h : x^3+y^3=D) (e : x*u*(2-D*u^3)=2*D*u^3-1) (hu : 1+D*u^3≠0) :
    Tangent D x y := by
  let A := D*u^3
  have eu : x*u*(2-A)=2*A-1 := by simpa only [A,mul_assoc] using e
  have un : u≠0 := by intro h; simp [h] at e
  have nz : 2-A≠0 := by intro hz;rw [hz,mul_zero,sub_eq_zero.mp hz |>.symm] at eu;norm_num at eu
  let B := -y*u*(2-A)/(1+A)
  have hb : B^3=A-1 := by
    unfold B
    rw [div_pow,div_eq_iff (pow_ne_zero _ hu)]
    have he : (x*u)^3+(y*u)^3=A := by unfold A;linear_combination u^3*h
    linear_combination -(2-A)^3*he + congrArg (fun z:F => z^3) eu
  refine ⟨1/u,B/u,?_,?_,?_,?_⟩
  · rw [div_pow,div_pow,one_pow,hb,←add_div,div_eq_iff (pow_ne_zero _ un)]
    unfold A
    ring
  · rw [div_pow,div_pow,one_pow,hb]
    intro hx
    have := (div_left_inj' (pow_ne_zero _ un)).mp hx
    exact nz (by linear_combination this)
  · rw [div_pow,div_pow,one_pow,hb]
    field_simp
    linear_combination eu
  · rw [div_pow,div_pow,one_pow,hb]
    have he : B*(1+A)= -y*u*(2-A) := div_mul_cancel₀ _ hu
    field_simp
    linear_combination he

variable {q : ℕ} [hq : Fact q.Prime]

def SmallRoot (q : ℕ) [Fact q.Prime] (D r d : ℤ) : Prop :=
  ∃ u : ℤ_[q], (r:ℤ_[q])*u*(2-D*u^3)=d*(2*D*u^3-1) ∧ PadicInt.toZMod u=0

theorem odd_root (n2 : q≠2) {D r d : ℤ} (nr : ¬(q:ℤ)∣r) (hd : (q:ℤ)∣d) :
    SmallRoot q D r d := by
  let f : ℤ[X] := C (2*r)*X-C (r*D)*X^4-C (2*d*D)*X^3+C d
  have fv : ((f.eval 0:ℤ):ZMod q)=0 := by
    simpa [f] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  have fd : ((f.derivative.eval 0:ℤ):ZMod q)≠0 := by
    have rn : (r:ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp nr
    have nz : (2:ZMod q) ≠ 0 := by
      exact_mod_cast (show ((2:ℕ):ZMod q) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two]
        exact n2)
    simpa [f,derivative_mul,derivative_X_pow] using mul_ne_zero nz rn
  obtain ⟨u,he,hu⟩ := PairSumFibers.hensel_simple f 0 fv fd
  refine ⟨u,?_,by simpa using hu⟩
  simp [f,map_ofNat] at he
  linear_combination he

theorem even_root {D r d : ℤ} (nr : ¬(2:ℤ)∣r) (hd : (4:ℤ)∣d) :
    SmallRoot 2 D r d := by
  obtain ⟨k,rfl⟩ := hd
  let f : ℤ[X] := C r*X-C (4*r*D)*X^4-C (16*k*D)*X^3+C k
  have hr : (r:ZMod 2)=1 := by
    have rn : (r:ZMod 2)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp nr
    exact (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ rn
  have h2 : (2:ZMod 2)=0 := by decide
  have h4 : (4:ZMod 2)=0 := by decide
  have h16 : (16:ZMod 2)=0 := by decide
  have fv : ((f.eval k:ℤ):ZMod 2)=0 := by
    simp [f,hr,h4,h16,←two_mul,h2]
  have fd : ((f.derivative.eval k:ℤ):ZMod 2)≠0 := by
    simp [f,derivative_mul,hr,h4,h16]
  obtain ⟨u,he,_⟩ := PairSumFibers.hensel_simple f k fv fd
  refine ⟨2*u,?_,by rw [map_mul,map_ofNat,h2,zero_mul]⟩
  simp [f,map_ofNat] at he
  push_cast
  linear_combination 4*he

theorem local_half {D : ℤ} {x y : ℚ} (e : x^3+y^3=D)
    (hd : q∣x.den) (h2 : q=2 → 4∣x.den) :
    Tangent (D:ℚ_[q]) (x:ℚ_[q]) (y:ℚ_[q]) := by
  have nd : ¬(q:ℤ)∣x.num := by
    intro d
    have hh := Int.natAbs_dvd_natAbs.mpr d
    rw [Int.natAbs_natCast] at hh
    exact hq.out.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hh hd)
  obtain ⟨u,he,hu⟩ : SmallRoot q D x.num x.den := by
    by_cases nq : q=2
    · subst q
      exact even_root nd (by exact_mod_cast h2 rfl)
    · exact odd_root nq nd (by exact_mod_cast hd)
  apply reciprocal (u:=(u:ℚ_[q])) (by exact_mod_cast e)
  · have hh := congrArg (fun z:ℤ_[q] => (z:ℚ_[q])) he
    change (x.num:ℚ_[q])*u*(2-D*(u:ℚ_[q])^3)=((x.den:ℤ):ℚ_[q])*(2*D*(u:ℚ_[q])^3-1) at hh
    push_cast at hh
    have hdn : (x.den:ℚ_[q])≠0 := by exact_mod_cast x.den_ne_zero
    apply mul_left_cancel₀ hdn
    have hn : (x:ℚ_[q])*x.den=x.num := by exact_mod_cast Rat.mul_den_eq_num x
    linear_combination hh + (u:ℚ_[q])*(2-D*(u:ℚ_[q])^3)*hn
  · have hn : 1+(D:ℤ_[q])*u^3≠0 := by
      intro h
      have hh := congrArg PadicInt.toZMod h
      simp [hu] at hh
    exact fun h => hn (Subtype.ext h)

end ThreeCubesResearch.LocalHalf
