import Dec30NXSolidNorm

/-! A congruence section of the rational norm with all new prime divisors controlled. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {D m b z g : ℤ}

theorem norm_residue (hb : b^3 ≡ D [ZMOD m]) (hg : b*g ≡ z [ZMOD m]) :
    (3*z^2)^3*b ≡ norm3 D (z^2*(2+b)) (z*(b-1)*g) ((b-1)*g^2) [ZMOD m] := by
  apply Int.ModEq.trans (b:=norm3 (b^3) (z^2*(2+b)) (z*(b-1)*g) ((b-1)*g^2))
  · rw [section_low]
    exact Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hg.symm.dvd _)
  unfold norm3
  exact (((hb.mul_right _).add_left _).add ((hb.pow 2).mul_right _)).sub
    ((((hb.mul_left _).mul_right _).mul_right _).mul_right _)

theorem adjust (h : m≠0) (hm : 3∣m) (hd : D≠0) (r s t : ℤ) :
    ∃ d : ℤ, norm3 D r s t ≡ d [ZMOD m] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣d → ¬(p:ℤ)∣m →
        ¬(p:ℤ)∣3 ∧ ¬(p:ℤ)∣D ∧ At p D := by
  obtain ⟨a,ea,az,fa⟩ := steer hd h r
  obtain ⟨b,eb,_,fb⟩ := steer az h s
  refine ⟨norm3 D a b t,?_,?_⟩
  · unfold norm3
    exact ((((ea.pow 3).add ((eb.pow 3).mul_left _)).add_right _).sub
      ((((ea.mul_left _).mul eb).mul_right _)))
  intro p hp q u
  let : Fact p.Prime := ⟨hp⟩
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr q
  unfold norm3 at e
  push_cast at e
  have ha (i : (p:ℤ)∣D) : (a:ZMod p)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (fa p hp u i).symm
  have nn : ¬(p:ℤ)∣D := by
    intro i
    have j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr i
    simp [ha i,j] at e
  refine ⟨fun k => u (k.trans hm),nn,root_of_norm (r:=a) (s:=b) (t:=t) e ?_⟩
  by_cases w : (a:ZMod p)=0
  · have l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp w
    have j : (b:ZMod p)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (fb p hp u l).symm
    exact .inr (by simp [j])
  exact .inl w

#print axioms norm_residue
#print axioms adjust

end Solid

end ThreeCubesResearch.NX
