module

public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Rational-root obstructions in the independent fixed-target degree-six
and degree-nine coefficient certificates. The digits are in descending order. -/

namespace ThreeCubesResearch.FixedSectionEliminants

public def homogeneous {R : Type*} [CommRing R] (cs : List ℤ) (x y : R) : R :=
  match cs with
  | [] => 0
  | a::t => (a:R)*x^t.length+y*homogeneous t x y

private theorem map_homogeneous {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : List ℤ) (x y : R) : f (homogeneous s x y) = homogeneous s (f x) (f y) := by
  induction s with
  | nil => simp [homogeneous]
  | cons a t ih => simp [homogeneous,ih]

private theorem scale {R : Type*} [CommRing R] (a : ℤ) (t : List ℤ) (u v k : R) :
    homogeneous (a::t) (k*u) (k*v)=k^t.length*homogeneous (a::t) u v := by
  induction t generalizing a with
  | nil => simp [homogeneous]
  | cons b t ih =>
    simp only [homogeneous,List.length_cons,mul_pow,pow_succ]
    have e := ih b
    simp only [homogeneous,mul_pow] at e
    linear_combination k*v*e

private theorem rational_nonzero (p : ℕ) (hp : 1<p) (a : ℤ) (cs : List ℤ)
    (residues : ∀ x y : ZMod p, x≠0 ∨ y≠0 → homogeneous (a::cs) x y≠0) (r : ℚ) :
    homogeneous (a::cs) r 1≠0 := by
  intro hz
  have scale' := scale a cs r 1 (r.den:ℚ)
  have den : (r.den:ℚ)*r = r.num := by
    have er := r.num_div_den
    have n : (r.den:ℚ)≠0 := by exact_mod_cast r.den_ne_zero
    field_simp at er; linear_combination -er
  rw [den,mul_one,hz,mul_zero] at scale'
  have zar : homogeneous (a::cs) r.num (r.den:ℤ)=0 := by
    apply Int.cast_injective (α:=ℚ)
    change (Int.castRingHom ℚ) _=(Int.castRingHom ℚ) (0:ℤ)
    rw [map_homogeneous,map_zero]
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using scale'
  have mod := congrArg (Int.castRingHom (ZMod p)) zar
  rw [map_homogeneous,map_zero] at mod
  simp only [Int.coe_castRingHom,Int.cast_natCast] at mod
  apply residues (r.num:ZMod p) (r.den:ZMod p) _ mod
  by_contra! zero
  have num := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp zero.1
  have de := (ZMod.natCast_eq_zero_iff r.den p).mp zero.2
  have dn : p∣r.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr num
  exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hp) (r.reduced ▸ Nat.dvd_gcd dn de)

public def twenty : List ℤ := [
  413976155031408237444281574228515625,
  5859022307801736948754673985486778125,
  11625351508581001327519415519748144894,
  516969730882391595946771725974316312,
  2315679195343168688199608760198984990,
  -782393355665029505937130363533850047,
  -9826344043366530366029752372809549,
  -11902410066189519228209011470483714,
  -1613041597441503467275380619261365,
  -201720126568039490845962143641719,
  -4080944567395950331170222562581,
  -1024001010501662864728586055807,
  1039814058060050646526693461,
  1496122809654355618663527102,
  -103371941394047861557984035,
  4396371707153337542271729,
  -61935839858989117038996,
  178977608512065038052,
  3482887840184135412,
  -54319379104414863,
  37709354223127]
public def four : List ℤ := [25,280,204,208,16]
public def seven : List ℤ := [3,-8,-21,-171,-513,-633,-375,-91]

set_option maxHeartbeats 1500000 in
public theorem no_twenty (r : ℚ) : homogeneous twenty r 1≠0 :=
  rational_nonzero 2 (by decide) twenty.head! twenty.tail (by decide +kernel) r

set_option maxHeartbeats 1500000 in
public theorem no_four (r : ℚ) : homogeneous four r 1≠0 :=
  rational_nonzero 11 (by decide) four.head! four.tail (by decide +kernel) r

public theorem no_seven (r : ℚ) : homogeneous seven r 1≠0 :=
  rational_nonzero 2 (by decide) seven.head! seven.tail (by decide +kernel) r

end ThreeCubesResearch.FixedSectionEliminants
