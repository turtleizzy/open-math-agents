import Dec30NXDGapCubes

/-! A minimal modular hypothesis and its consequences at two and three. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {n h m : ℤ}

/-- All local tests here are finite congruences. -/
def Local (n h : ℤ) : Prop :=
  ∀ m : ℤ, m≠0 → ∃ x y z : ℤ, x+y=h ∧ n ≡ z^3+x^3+y^3 [ZMOD m]

theorem of_norm (s : ∀ m : ℤ, m≠0 → ∃ x y z : ℤ,
    n=z^3+h*(x^2-x*y+y^2) ∧ m∣x+y-h) : Local n h := by
  intro m i
  obtain ⟨x,y,z,e,f⟩ := s m i
  have g : h-x ≡ y [ZMOD m] :=
    Int.modEq_iff_dvd.mpr (by rw [show y-(h-x)=x+y-h by ring]; exact f)
  have j := coefficient_mod e
    (show m ∣ h-(x+y) by rw [←dvd_neg,neg_sub]; exact f)
  exact ⟨x,h-x,z,by ring,(Int.modEq_iff_dvd.mpr j).symm.trans ((g.symm.pow 3).add_left _)⟩

theorem of_triple {x y z : ℤ} (e : z^3+x^3+y^3=n) : Local n (x+y) :=
  fun _ _ => ⟨x,y,z,rfl,by rw [e]⟩

theorem Local.three (s : Local n h) (i : n%9=6) : h%3=1 := by
  obtain ⟨x,y,z,rfl,j⟩ := s 9 (by decide)
  have g : x^3+y^3+z^3 ≡ 6 [ZMOD 9] := by
    rw [show x^3+y^3+z^3=z^3+x^3+y^3 by ring]
    unfold Int.ModEq at *
    omega
  have v := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr g
  push_cast at v
  have f := gap_mod_three _ _ _ v
  have k := (ZMod.intCast_eq_intCast_iff (3*(x+y)) 3 9).mp (by push_cast; exact f)
  unfold Int.ModEq at k
  omega

theorem Local.two (s : Local n h) (i : n%8=2) (j : 2∣h) : h%8=2 := by
  obtain ⟨x,y,z,rfl,a⟩ := s 8 (by decide)
  have g : x^3+y^3+z^3 ≡ 2 [ZMOD 8] := by
    rw [show x^3+y^3+z^3=z^3+x^3+y^3 by ring]
    unfold Int.ModEq at *
    omega
  have v := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr g
  have w := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*(x+y)) 8).mpr (by omega)
  push_cast at v w
  have f := gap_mod_two _ _ _ v w
  have k := (ZMod.intCast_eq_intCast_iff (x+y) 2 8).mp (by push_cast; exact f)
  unfold Int.ModEq at k
  omega

#print axioms of_norm
#print axioms Local.three
#print axioms Local.two

end DGap

end ThreeCubesResearch.NX
