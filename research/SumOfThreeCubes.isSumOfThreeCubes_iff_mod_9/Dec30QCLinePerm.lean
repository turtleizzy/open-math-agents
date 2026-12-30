import Dec30QCLineDiff
import Mathlib.FieldTheory.Finite.Basic

/-! The level polynomial permutes all prime powers when its leading root vanishes simply. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p : ℕ} [Fact p.Prime]
variable {M N R S x y z : ℤ}

theorem cop_mod {a : ℤ} (h : (a : ZMod p) ≠ 0) : IsCoprime (p:ℤ) a := by
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective ((a:ZMod p)⁻¹)
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (1-v*a) p).mp (by
    push_cast
    rw [hv,inv_mul_cancel₀ h,sub_self])
  exact ⟨u,v,by linear_combination -hu⟩

def values (m : ℕ) (M N R S x y z : ℤ) : ZMod m → ZMod m :=
  cub x y z (dx M N R S : ℤ) (dy M N S : ℤ) (dz M N R S : ℤ)

theorem cast_axis (m : ℕ) (j : ℤ) :
    ((axis M N R S x y z j : ℤ) : ZMod m)=values m M N R S x y z j := by
  unfold axis values cub
  push_cast
  try rfl

theorem permutes (hf : Frame M N R S) (hr : Row M N R S x y z)
    (hp : (P M N S : ZMod p)=0) (hs : ((-3*M*(R+S):ℤ):ZMod p)≠0)
    (k : ℕ) : Function.Bijective (values (p^k) M N R S x y z) := by
  suffices i : Function.Injective (values (p^k) M N R S x y z) from
    ⟨i,Finite.surjective_of_injective i⟩
  intro a b h
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective b
  rw [←cast_axis,←cast_axis,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at h
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  obtain ⟨c,e⟩ := weighted hf hr j i
  have hc : IsCoprime (p:ℤ) (-3*M*(R+S)+P M N S*c) := by
    apply cop_mod
    rw [Int.cast_add,Int.cast_mul (P M N S),hp,zero_mul,add_zero]
    exact hs
  have hc' : IsCoprime ((p^k:ℕ):ℤ) (-3*M*(R+S)+P M N S*c) := by
    rw [Nat.cast_pow]
    exact hc.pow_left
  apply hc'.dvd_of_dvd_mul_right
  rw [←e]
  exact dvd_mul_of_dvd_right h _

#print axioms cop_mod
#print axioms cast_axis
#print axioms permutes

end Line

end ThreeCubesResearch.QC
