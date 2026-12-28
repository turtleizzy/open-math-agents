import Dec28EBGridPhase
import Dec27CRLift
import Mathlib.Data.ZMod.Units

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {p : ℕ} [Fact p.Prime]

theorem unit_cast {b : ℤ} (k : ℕ) (h : (b:ZMod p)≠0) : IsUnit (b:ZMod (p^k)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime,Nat.cast_pow]
  exact ((ZMod.coe_int_isUnit_iff_isCoprime ..).mp (isUnit_iff_ne_zero.mpr h)).pow_left

theorem root_three {b : ℤ} (k : ℕ) (h : b%9=1 ∨ b%9=8) :
    ∃ z : ZMod (3^k), z^3=b := by
  obtain ⟨c,hc,u⟩ : ∃ c : ℤ, ¬3∣1*c^2 ∧ 9∣1*c^3-b := by
    rcases h with h|h
    · exact ⟨1,by decide,by norm_num;omega⟩
    exact ⟨-1,by decide,by norm_num;omega⟩
  obtain ⟨z,e⟩ := CubicReturn.Line.cube_three 1 b c hc u k
  have j := (ZMod.intCast_zmod_eq_zero_iff_dvd (1*z^3-b) (3^k)).mpr (by simpa using e)
  exact ⟨z,sub_eq_zero.mp (by simpa using j)⟩

theorem root_pp (hp : p≠3) (k : ℕ) {a b : ℤ} {c : ZMod p}
    (j : (a:ZMod p)≠0) (nz : c≠0) (w : (a:ZMod p)*c^3=b) :
    ∃ z : ZMod (p^k), (a:ZMod (p^k))*z^3=b := by
  have t : (3:ZMod p)≠0 := by
    rw [Ne,←Nat.cast_ofNat (n:=3),ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three]
    exact hp
  let d : ℤ := c.val
  have h : (d:ZMod p)=c := by simp [d]
  have r : (p:ℤ)∣a*d^3-b := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h,w,sub_self]
  have nc : ((3*a*d^2:ℤ):ZMod p)≠0 := by
    push_cast
    rw [h]
    exact mul_ne_zero (mul_ne_zero t j) (pow_ne_zero 2 nz)
  obtain ⟨z,e⟩ := CubicReturn.Line.cube_regular p a b d nc r k
  have e' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*z^3-b) (p^k)).mpr (by simpa using e)
  exact ⟨z,sub_eq_zero.mp (by simpa using e')⟩

#print axioms root_three
#print axioms root_pp

end ThreeCubesResearch.FixedGrid
