import Dec28SpinStep
import Dec28SpinRegular
import Dec26InertPatch

/-! A double coordinate supplies the extra congruence at the chosen inert prime. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {q : ℕ} {k n : ℤ}

theorem inert_start (hp : q.Prime) (h2 : q%3=2) (ht : q≠2)
    (hn : ¬(q:ℤ)∣n) (hk : (q:ℤ)∣k) :
    ∃ a : ℤ, Row n q k a a 0 := by
  let : Fact q.Prime := ⟨hp⟩
  have nt : (2:ZMod q)≠0 := by
    rw [Ne,←Nat.cast_ofNat (n:=2),ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact ht
  have nn : (n:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  obtain ⟨r,hr⟩ := CubicPatch.inert_cube h2 ((n:ZMod q)/2)
  have nr : r≠0 := by
    intro h
    exact div_ne_zero nn nt (by rw [←hr,h,zero_pow (by decide)])
  let a : ℤ := r.val
  have ha : (a:ZMod q)=r := by simp [a]
  refine ⟨a,?_,?_,?_⟩
  · rw [←ZMod.intCast_eq_intCast_iff]
    unfold source
    push_cast
    rw [ha, hr]
    field_simp
    ring
  · apply (ZMod.coe_int_isUnit_iff_isCoprime _ q).mp
    rw [isUnit_iff_ne_zero]
    unfold denominator energy
    push_cast
    simp [ha,nr,sq,sub_self]
  · rw [sub_self,zero_add,Int.modEq_iff_dvd,sub_zero]
    exact dvd_mul_of_dvd_left hk _

end ThreeCubesResearch.Spin
