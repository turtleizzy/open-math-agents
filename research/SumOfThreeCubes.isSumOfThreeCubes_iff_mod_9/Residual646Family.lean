import Residual646Criterion

/-! A family of binomial exclusions using two residue maps at the same prime. -/

namespace ThreeCubesResearch.Residual646Family

open Residual646Criterion

private instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private def translatedUnit (a : ℤ) : U (a^3+1) := ⟨⟨-a,1,0⟩,by dsimp [Residual646Criterion.norm]; ring⟩

private theorem translated_value (a : ℤ) (t : ZMod 31) (ht : t^3=((a^3+1:ℤ):ZMod 31)) :
    ev t ht (translatedUnit a)=t-(a:ZMod 31) := by
  change (((-a:ℤ):ZMod 31)+(1:ℤ)*t+(0:ℤ)*t^2)=t-(a:ZMod 31)
  push_cast
  ring

/-- When 38 divides a³+1 and a is a positive multiple of 31, the cofactor
a³+1 cannot occur in a representation of 114. -/
theorem translated_binomial {a : ℤ} (ha : 0<a) (h31 : 31∣a) (h38 : 38∣a^3+1)
    (z u : ℤ) : z^3+(a^3+1)*u^3≠114 := by
  intro h
  have a31 : (a:ZMod 31)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 31).2 h31
  have m31 : ((a^3+1:ℤ):ZMod 31)=1 := by push_cast; simp [a31]
  have source : (5:ZMod 31)^3=↑(a^3+1:ℤ) := by rw [m31];decide
  have target : (1:ZMod 31)^3=↑(a^3+1:ℤ) := by rw [m31];decide
  have units (v : U (a^3+1)) : (ev 1 target v)^10=1 := by
    apply residue_transfer source target (by linarith [pow_pos ha 3] : 1<a^3+1) (translatedUnit a) 10 _ _ _ v
    · rw [translated_value,a31,sub_zero]
      decide +kernel
    · decide +kernel
    · rw [translated_value,a31,sub_zero,one_pow]
  have m38 : ((a^3+1:ℤ):ZMod 38)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 38).2 h38
  have eq := congrArg (Int.castRingHom (ZMod 38)) h
  change ((z^3+(a^3+1)*u^3:ℤ):ZMod 38)=((114:ℤ):ZMod 38) at eq
  rw [Int.cast_add,Int.cast_mul,m38,zero_mul,add_zero,Int.cast_pow] at eq
  have rz := (show ∀ b : ZMod 38, b^3=0 → b=0 by decide +kernel) (z:ZMod 38)
    (eq.trans (by decide))
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 38).1 rz
  exact Residual646Criterion.binomial (m:=a^3+1) (1:ZMod 31) target 10
    (by decide : (114:ℤ)≠0) units (by decide +kernel) z u ⟨k,by rw [hk];ring⟩ h

theorem example_binomial (z u : ℤ) : z^3+7065729848270*u^3≠114 := by
  exact translated_binomial (a:=19189) (by decide) (by decide) (by decide) z u

end ThreeCubesResearch.Residual646Family
