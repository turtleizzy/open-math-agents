import FixedSourcePolarResultant
import Mathlib

/-! A single explicit integer bounds the content of every primitive
direction at a primitive source, including prime powers. -/
namespace ThreeCubesResearch.FixedSourcePolarContent
open FixedSourcePolarResultant

def primitive (p : ℕ) (a b c : ℤ) := ¬(p:ℤ)∣a ∨ ¬(p:ℤ)∣b ∨ ¬(p:ℤ)∣c

private theorem pivot {p e : ℕ} (hp : p.Prime) (ep : 0<e) {a b c x y z : ℤ}
    (pa : ¬(p:ℤ)∣a) (direction : primitive p x y z)
    (lin : (p:ℤ)^e∣a^2*x+b^2*y+c^2*z) (quad : (p:ℤ)^e∣a*x^2+b*y^2+c*z^2)
    (cub : (p:ℤ)^e∣x^3+y^3+z^3) : (p:ℤ)^e∣obstruction a b c := by
  let R := ZMod (p^e)
  have pr := Nat.prime_iff_prime_int.mp hp
  have rest : ¬(p:ℤ)∣y ∨ ¬(p:ℤ)∣z := by
    by_contra! h
    have ux : ¬(p:ℤ)∣x := direction.resolve_right (by tauto)
    have whole := (dvd_pow_self (p:ℤ) ep.ne').trans lin
    have ax : (p:ℤ)∣a^2*x := (dvd_add_left (dvd_mul_of_dvd_right h.1 _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right h.2 _)).mp whole)
    exact (pr.dvd_mul.mp ax).elim (fun v => pa (pr.dvd_of_dvd_pow v)) ux
  have unit (w : ℤ) (hn : ¬(p:ℤ)∣w) : IsUnit (w:R) := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime w (p^e)).mpr
    rw [Nat.cast_pow]
    exact (pr.coprime_iff_not_dvd.mpr hn).pow_left
  have zero (w : ℤ) (h : (p:ℤ)^e∣w) : (w:R)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd w (p^e)).mpr (by simpa using h)
  have l := zero _ lin
  have q := zero _ quad
  have f := zero _ cub
  have cast_mul (r s : ℤ) : ((r*s:ℤ):R)=(r:R)*(s:R) := Int.cast_mul ..
  simp only [Int.cast_add,cast_mul,Int.cast_pow] at l q f
  have result : obstruction (a:R) (b:R) (c:R)=0 := by
    rcases rest with py | pz
    · have v := at_units (b:=(c:R)) (c:=(b:R)) (x:=(x:R)) (y:=(z:R)) (ua:=unit a pa) (uz:=unit y py)
        (by linear_combination l) (by linear_combination q) (by linear_combination f)
      unfold obstruction at *
      linear_combination v
    · exact at_units (unit a pa) (unit z pz) l q f
  have cast : ((obstruction a b c:ℤ):R)=0 := by unfold obstruction at *;push_cast;exact result
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^e)).mp cast

theorem prime_power {p e : ℕ} (hp : p.Prime) {a b c x y z : ℤ}
    (source : primitive p a b c) (direction : primitive p x y z)
    (lin : (p:ℤ)^e∣a^2*x+b^2*y+c^2*z) (quad : (p:ℤ)^e∣a*x^2+b*y^2+c*z^2)
    (cub : (p:ℤ)^e∣x^3+y^3+z^3) : (p:ℤ)^e∣obstruction a b c := by
  rcases Nat.eq_zero_or_pos e with rfl | ep
  · simp
  rcases source with pa | pb | pc
  · exact pivot hp ep pa direction lin quad cub
  · have dir : primitive p y x z := by unfold primitive at *;tauto
    have h := pivot hp ep (b:=a) (c:=c) pb dir
      (by simpa only [add_comm (a^2*x)] using lin)
      (by simpa only [add_comm (a*x^2)] using quad)
      (by simpa only [add_comm (x^3)] using cub)
    simpa only [obstruction,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using h
  · have dir : primitive p z y x := by unfold primitive at *;tauto
    have h := pivot hp ep (b:=b) (c:=a) pc dir
      (by simpa only [add_comm,add_left_comm,add_assoc] using lin)
      (by simpa only [add_comm,add_left_comm,add_assoc] using quad)
      (by simpa only [add_comm,add_left_comm,add_assoc] using cub)
    simpa only [obstruction,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using h

theorem divides {d : ℕ} {a b c x y z : ℤ}
    (primitive_source : ∀p : ℕ,p.Prime → primitive p a b c)
    (primitive_direction : ∀p : ℕ,p.Prime → primitive p x y z)
    (lin : (d:ℤ)∣a^2*x+b^2*y+c^2*z) (quad : (d:ℤ)∣a*x^2+b*y^2+c*z^2)
    (cub : (d:ℤ)∣x^3+y^3+z^3) : (d:ℤ)∣obstruction a b c := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p e hp pe
  have hi : (p:ℤ)^e∣d := by exact_mod_cast pe
  have bound := prime_power hp (primitive_source p hp) (primitive_direction p hp)
    (hi.trans lin) (hi.trans quad) (hi.trans cub)
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr bound

#print axioms prime_power
#print axioms divides
end ThreeCubesResearch.FixedSourcePolarContent
