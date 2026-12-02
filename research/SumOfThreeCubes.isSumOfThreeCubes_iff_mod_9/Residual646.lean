import Residual646Criterion

/-! At radicand 646 the cubic order has a norm-one unit with a noncube
reduction at 43 and reduction one at 67. -/

namespace ThreeCubesResearch.Residual646

open Residual646Criterion

abbrev U := Residual646Criterion.U 646

private instance : Fact (Nat.Prime 43) := ⟨by decide⟩
private instance : Fact (Nat.Prime 67) := ⟨by decide⟩

private abbrev ev43 := ev (m:=646) (1:ZMod 43) (by decide)
private abbrev ev67 := ev (m:=646) (8:ZMod 67) (by decide)

private def explicitUnit : U := ⟨⟨-85889884787,8233593084,196896969⟩,by decide +kernel⟩

theorem cyclic (q : U) (hq : q≠1) : ∃ g : U, ∀ x : U, ∃ k : ℤ, g^k=x :=
  Residual646Criterion.cyclic (by decide) q hq

theorem trivial_character (v : U) : (ev67 v)^22=1 := by
  apply residue_transfer (m:=646) (R:=ZMod 43) (r:=1) (S:=ZMod 67) (s:=8)
    (by decide) (by decide) (by decide) explicitUnit 22 _ _ _ v
  · change ∀ b : ZMod 43, b^3≠ev43 explicitUnit
    rw [show ev43 explicitUnit=5 by decide +kernel]
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The integral Thue equation for cofactor 646 has no solutions. -/
theorem binomial (z u : ℤ) : z^3+646*u^3≠114 := by
  intro h
  have eq := congrArg (Int.castRingHom (ZMod 38)) h
  change ((z^3+646*u^3:ℤ):ZMod 38)=((114:ℤ):ZMod 38) at eq
  push_cast at eq
  have zero : (z:ZMod 38)^3=0 := by
    simpa [show (646:ZMod 38)=0 by decide,show (114:ZMod 38)=0 by decide] using eq
  have rz := (show ∀ a : ZMod 38, a^3=0 → a=0 by decide +kernel) _ zero
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 38).1 rz
  exact Residual646Criterion.binomial (m:=646) (8:ZMod 67) (by decide) 22
    (by decide : (114:ℤ)≠0) trivial_character (by decide +kernel) z u
    ⟨k,by rw [hk];ring⟩ h

end ThreeCubesResearch.Residual646
