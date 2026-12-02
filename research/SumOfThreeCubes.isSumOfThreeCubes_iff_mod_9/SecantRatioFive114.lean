module

public import PrimitiveSecantDirection
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! The invariant reverse-polar ratio misses the entire 5-adic class
1 modulo 5 at the denominator-two point for 114. -/

namespace ThreeCubesResearch.SecantRatioFive114
open PrimitiveSecantDirection

@[expose] public def center : Fin 3 → ℤ := ![55956937,-14232281,-55648340]

private def V {R : Type*} [CommRing R] (x y z : R) :=
  x^2*55956937+y^2*(-14232281)+z^2*(-55648340)
private def U {R : Type*} [CommRing R] (x y z : R) :=
  55956937^2*x+(-14232281)^2*y+(-55648340)^2*z

private def down : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5∣25) _

private theorem table : ∀ x y z : ZMod 25, down x≠0 ∨ down y≠0 ∨ down z≠0 →
    down (V x y z)=0 → down (U x y z)=0 ∧ V x y z≠0 := by
  intro x y z hprim hv
  have b0 : down 55956937=(55956937:ZMod 5) := by decide
  have b1 : down 14232281=(14232281:ZMod 5) := by decide
  have b2 : down 55648340=(55648340:ZMod 5) := by decide
  have e : V (down x) (down y) (down z)=0 := by simpa [V,b0,b1,b2] using hv
  have small : ∀ a b c : ZMod 5, V a b c=0 → a=0 ∧ b=0 := by decide +kernel
  obtain ⟨hx,hy⟩ := small _ _ _ e
  have hz : down z≠0 := hprim.resolve_left (not_not_intro hx) |>.resolve_left (not_not_intro hy)
  have sq : ∀ a : ZMod 25, down a=0 → a^2=0 := by decide +kernel
  have last : ∀ a : ZMod 25, down a≠0 → a^2*(-55648340)≠0 := by decide +kernel
  constructor
  · simp [U,hx,hy,show down 55648340=0 by decide]
  · simpa only [V,sq x hx,sq y hy,zero_mul,zero_add] using last z hz

private theorem valuation {x y z : ℤ} (h : ¬(5:ℤ)∣x ∨ ¬(5:ℤ)∣y ∨ ¬(5:ℤ)∣z)
    (hv : (5:ℤ)∣V x y z) : (5:ℤ)∣U x y z ∧ ¬(25:ℤ)∣V x y z := by
  have vcast : ((V x y z:ℤ):ZMod 25)=V (x:ZMod 25) y z := by
    unfold V; push_cast; ring
  have ucast : ((U x y z:ℤ):ZMod 25)=U (x:ZMod 25) y z := by
    unfold U; push_cast; ring
  have he {w : ℤ} : down (w:ZMod 25)=0 ↔ (5:ℤ)∣w := by
    rw [map_intCast]; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hh := table (x:ZMod 25) y z (h.imp (· ∘ he.mp) (Or.imp (· ∘ he.mp) (· ∘ he.mp)))
    (vcast ▸ he.mpr hv)
  exact ⟨he.mp (ucast ▸ hh.1),fun hd => hh.2 (vcast ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr hd)⟩

private theorem cancel5 {a v : ℤ} (hv : (5:ℤ)∣v) (hbad : ¬(25:ℤ)∣v)
    (h : (25:ℤ)∣a*v) : (5:ℤ)∣a := by
  obtain ⟨z,hz⟩ := hv
  have hn : ¬(5:ℤ)∣z := by
    rintro ⟨m,hm⟩
    exact hbad ⟨m,by rw [hz,hm]; ring⟩
  obtain ⟨m,hm⟩ := h
  rw [hz] at hm
  have hd : (5:ℤ)∣a*z := ⟨m,by apply mul_left_cancel₀ (by decide : (5:ℤ)≠0); linear_combination hm⟩
  exact ((show Prime (5:ℤ) by exact Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_mul.mp hd).resolve_right hn

private theorem exclude {K V U e t r s : ℤ} (hprim : ¬(5:ℤ)∣e ∨ ¬(5:ℤ)∣t)
    (hs : ¬(5:ℤ)∣s) (hr : (5:ℤ)∣r-s)
    (hval : (5:ℤ)∣V → (5:ℤ)∣U ∧ ¬(25:ℤ)∣V)
    (h1 : s*t*V=2*e*(r-s)*U) (h2 : 3*(2*r-s)*e*V= -2*t*(r-s)*K) : False := by
  have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hz : ¬(5:ℤ)∣2*r-s := by
    intro hd
    have hh := dvd_sub hd (dvd_mul_of_dvd_right hr 2)
    exact hs ((show (2*r-s)-2*(r-s)=s by ring) ▸ hh)
  have hpz : ¬(5:ℤ)∣3*(2*r-s) := fun h => (p.dvd_mul.mp h).elim (by decide : ¬(5:ℤ)∣3) hz
  have contra (he5 : (5:ℤ)∣e) (ht5 : (5:ℤ)∣t) : False := hprim.elim (· he5) (· ht5)
  have hv : (5:ℤ)∣V := by
    by_contra nv
    have dv1 : (5:ℤ)∣s*t*V := h1 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _
    have dv2 : (5:ℤ)∣3*(2*r-s)*e*V := h2 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _
    exact contra ((p.dvd_mul.mp ((p.dvd_mul.mp dv2).resolve_right nv)).resolve_left hpz)
      ((p.dvd_mul.mp ((p.dvd_mul.mp dv1).resolve_right nv)).resolve_left hs)
  obtain ⟨hu,hn⟩ := hval hv
  have dv1 : (25:ℤ)∣s*t*V := by
    rw [h1]; obtain ⟨u,hu⟩ := hu; obtain ⟨k,hk⟩ := hr
    exact ⟨2*e*k*u,by rw [hu,hk]; ring⟩
  have ht5 := (p.dvd_mul.mp (cancel5 hv hn dv1)).resolve_left hs
  have dv2 : (25:ℤ)∣3*(2*r-s)*e*V := by
    rw [h2]; obtain ⟨u,hu⟩ := ht5; obtain ⟨k,hk⟩ := hr
    exact ⟨-2*u*k*K,by rw [hu,hk]; ring⟩
  exact contra ((p.dvd_mul.mp (cancel5 hv hn dv2)).resolve_left hpz) ht5

/-- No direction whose affine parameter t/e is reduced and which is
primitive at 5 realizes a reverse-polar ratio r/s congruent to 1 modulo 5. -/
public theorem no_ratio {e t r s : ℤ} {Q h : Fin 3 → ℤ} (ht : t≠0)
    (hprim : ¬(5:ℤ)∣e ∨ ¬(5:ℤ)∣t) (hp : ¬(5:ℤ)∣h 0 ∨ ¬(5:ℤ)∣h 1 ∨ ¬(5:ℤ)∣h 2)
    (hQ : total Q=114*e^3) (hd : ∀ j, e*center j+t*h j=2*Q j)
    (hs : ¬(5:ℤ)∣s) (hr : (5:ℤ)∣r-s) :
    s*(polar Q center-228*e^2)≠r*e*(polar center Q-456*e) := by
  intro ratio
  let a:=polar center Q-456*e
  let b:=polar Q center-228*e^2
  have p0 : center 0=55956937 := rfl
  have p1 : center 1= -14232281 := rfl
  have p2 : center 2= -55648340 := rfl
  have eA : 2*a=t*polar center h := by
    dsimp [a,polar]
    have d0:=hd 0; have d1:=hd 1; have d2:=hd 2
    simp only [p0,p1,p2] at d0 d1 d2 ⊢
    linear_combination -55956937^2*d0-(-14232281)^2*d1-(-55648340)^2*d2
  have eV : t^2*polar h center=4*(b-e*a) := by
    dsimp [a,b,polar]
    have sq (j : Fin 3) : (t*h j)^2=(2*Q j-e*center j)^2 := by
      rw [show t*h j=2*Q j-e*center j by linear_combination hd j]
    have d0:=sq 0; have d1:=sq 1; have d2:=sq 2
    simp only [p0,p1,p2] at d0 d1 d2 ⊢
    linear_combination 55956937*d0+(-14232281)*d1+(-55648340)*d2
  have h1 : s*t*polar h center=2*e*(r-s)*polar center h := by
    apply mul_left_cancel₀ ht
    change s*b=r*e*a at ratio
    linear_combination s*eV+4*ratio+2*e*(r-s)*eA
  have charge := direction_equation ht (by decide +kernel : total center=114*2^3) hQ hd
  have h2 : 3*(2*r-s)*e*polar h center= -2*t*(r-s)*total h := by
    apply mul_left_cancel₀ ht
    linear_combination 2*(r-s)*charge+3*e*h1
  exact exclude hprim hs hr (valuation hp) h1 h2

private theorem primitive_scale (D : Fin 3 → ℤ) (hne : ∃ j, D j≠0) :
    ∃ (t : ℤ) (h : Fin 3 → ℤ), t≠0 ∧ (∀ j, D j=t*h j) ∧
      (¬(5:ℤ)∣h 0 ∨ ¬(5:ℤ)∣h 1 ∨ ¬(5:ℤ)∣h 2) := by
  let g:=content (D 0) (D 1) (D 2)
  have gd (j : Fin 3) : (g:ℤ)∣D j := by
    apply Int.natAbs_dvd_natAbs.mp
    simp only [Int.natAbs_natCast]
    fin_cases j
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  choose h hh using gd
  have hg : g≠0 := by
    intro h0; obtain ⟨j,hj⟩ := hne
    exact hj (by simpa only [h0,Nat.cast_zero,zero_mul] using hh j)
  refine ⟨g,h,by exact_mod_cast hg,hh,?_⟩
  by_contra! hc
  have ds (j : Fin 3) (hj : (5:ℤ)∣h j) : 5*g∣(D j).natAbs := by
    obtain ⟨m,hm⟩ := hj
    rw [hh j,hm,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact ⟨m.natAbs,by change g*(5*m.natAbs)=5*g*m.natAbs; ring⟩
  have he : 5*g∣g := Nat.dvd_gcd (ds 0 hc.1) (Nat.dvd_gcd (ds 1 hc.2.1) (ds 2 hc.2.2))
  have gb := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) he
  omega

/-- The forbidden mod-5 class applies to every distinct rational point on
the surface, given projective coordinates primitive at 5. -/
public theorem no_projective_ratio {e r s : ℤ} {Q : Fin 3 → ℤ}
    (hQ : total Q=114*e^3) (hneq : ∃ j, 2*Q j≠e*center j)
    (hprim : ¬(5:ℤ)∣e ∨ ¬(5:ℤ)∣Q 0 ∨ ¬(5:ℤ)∣Q 1 ∨ ¬(5:ℤ)∣Q 2)
    (hs : ¬(5:ℤ)∣s) (hr : (5:ℤ)∣r-s) :
    s*(polar Q center-228*e^2)≠r*e*(polar center Q-456*e) := by
  let D (j : Fin 3):=2*Q j-e*center j
  obtain ⟨j,hj⟩ := hneq
  obtain ⟨t,h,ht,hd,h5⟩ := primitive_scale D ⟨j,sub_ne_zero.mpr hj⟩
  have line (j : Fin 3) : e*center j+t*h j=2*Q j := by
    have zz:=hd j; dsimp [D] at zz; linear_combination -zz
  have cop : ¬(5:ℤ)∣e ∨ ¬(5:ℤ)∣t := by
    by_contra! bad
    have every (j : Fin 3) : (5:ℤ)∣Q j := by
      have hh : (5:ℤ)∣2*Q j := line j ▸ dvd_add (dvd_mul_of_dvd_left bad.1 _) (dvd_mul_of_dvd_left bad.2 _)
      have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact (p.dvd_mul.mp hh).resolve_left (by decide)
    exact hprim.elim (· bad.1) (fun z => z.elim (· (every 0)) (fun z' => z'.elim (· (every 1)) (· (every 2))))
  exact no_ratio ht cop h5 hQ line hs hr

end ThreeCubesResearch.SecantRatioFive114
