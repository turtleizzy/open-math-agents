module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic and rational-root steps in the denominator obstruction on the
binary curve at 114. The Mordell–Weil rank and generator use independent
elliptic-curve data. -/

namespace ThreeCubesResearch.TwoCubeIsogeny114

public theorem mordell_model {u v : ℚ} (h : u^3+v^3=114) :
    (513*(u-v)/(u+v))^2=(342/(u+v))^3-87723 := by
  have huv : u+v≠0 := by
    intro he
    have impossible : (114:ℚ)=0 := by
      linear_combination (u^2-u*v+v^2)*he-h
    norm_num at impossible
  field_simp
  linear_combination 350892*h

public theorem image_on_curve {u v n : ℚ} (h : u^3+v^3=n) :
    ((u^3-v^3)/2)^2=(-u*v)^3+(n/2)^2 := by
  rw [← h]
  ring

public theorem image_of_seed :
    -(9109/1878:ℚ)*(-901/1878)=8207209/3526884 ∧
    ((9109/1878:ℚ)^3-(-901/1878)^3)/2=378270257365/6623488152 ∧
    (8207209:ℕ).Coprime (1878^2) ∧ 1878=2*3*313 := by
  norm_num
  decide +kernel

public theorem primitive_product {a b d n p : ℤ} (he : a^3+b^3=n*d^3)
    (hp : Prime p) (hd : p∣d) (hprim : ¬ (p∣a ∧ p∣b)) : ¬p∣a*b := by
  have hr : p∣n*d^3 := dvd_mul_of_dvd_right (dvd_pow hd (by decide : 3≠0)) _
  rw [← he] at hr
  intro hab
  rcases hp.dvd_mul.mp hab with ha | hb
  · have hb3 := (dvd_add_right (dvd_pow ha (by decide : 3≠0))).mp hr
    exact hprim ⟨ha,hp.dvd_of_dvd_pow hb3⟩
  · have ha3 := (dvd_add_left (dvd_pow hb (by decide : 3≠0))).mp hr
    exact hprim ⟨hp.dvd_of_dvd_pow ha3,hb⟩

private def reduceTwo : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2∣8) (ZMod 2)

private theorem units_mod_eight : ∀ a b d : ZMod 8, b^2=a^3-87723*d^6 →
    reduceTwo d≠0 → reduceTwo a≠0 := by decide +kernel

public theorem integral_x_odd {a b d : ℤ} (h : b^2=a^3-87723*d^6)
    (hd : ¬2∣d) : ¬2∣a := by
  have e := congrArg (Int.castRingHom (ZMod 8)) h
  simp only [map_sub,map_mul,map_pow,map_ofNat,Int.coe_castRingHom] at e
  have hu := units_mod_eight _ _ _ e
  rw [map_intCast,map_intCast] at hu
  exact fun hdvd => hu (fun he => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mp he))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr hdvd)

private theorem quartic_mod_two : ∀ a b : ZMod 2, a≠0 ∨ b≠0 →
    a^4-313*a^3*b+701784*a*b^3+27457299*b^4≠0 := by decide +kernel

public theorem no_rational_half {x y : ℚ} (h : y^2=x^3-87723) :
    (3*x^2)^2-8*x*y^2≠313*y^2 := by
  intro hx
  have quartic : x^4-313*x^3+701784*x+27457299=0 := by
    linear_combination hx+(8*x+313)*h
  have hn : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hnume : (x.num:ℚ)=x*(x.den:ℚ) := (div_eq_iff hn).mp x.num_div_den
  have hh : (x.num:ℚ)^4-313*(x.num:ℚ)^3*(x.den:ℚ)+701784*(x.num:ℚ)*(x.den:ℚ)^3+
      27457299*(x.den:ℚ)^4=0 := by
    rw [hnume]
    linear_combination (x.den:ℚ)^4*quartic
  have z : x.num^4-313*x.num^3*(x.den:ℤ)+701784*x.num*(x.den:ℤ)^3+
      27457299*(x.den:ℤ)^4=0 := by
    exact_mod_cast hh
  have e := congrArg (Int.castRingHom (ZMod 2)) z
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom,
    Int.cast_natCast] at e
  apply quartic_mod_two (x.num:ZMod 2) (x.den:ZMod 2) _ e
  by_contra! zero
  have num := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num 2).mp zero.1
  have de := (ZMod.natCast_eq_zero_iff x.den 2).mp zero.2
  have dn : 2∣x.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr num
  exact (by decide : ¬ 2∣1) (x.reduced ▸ Nat.dvd_gcd dn de)

end ThreeCubesResearch.TwoCubeIsogeny114
