import Dec27TransferNorm

/-! A fixed finite product covers all required corrections before the cube base is chosen. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b d : ℤ} {A B : Eis}

structure Supply (b : ℤ) (P M : ℕ) (d : ℤ) : Prop where
  good : Good b P d
  covers : ∀ A : Eis, Good b P A.norm →
    ∃ U : Eis, Good b P U.norm ∧ U.norm∣d ∧ Rel M U A

theorem supply (r : Range b P M) : ∃ d : ℤ, Supply b P M d := by
  classical
  have : NeZero M := ⟨r.pos.ne'⟩
  let tag (A : Eis) : ZMod M × ZMod M := (A.re,A.im)
  have sel (t : ZMod M × ZMod M) :
      ∃ U : Eis, Good b P U.norm ∧ ∀ A : Eis, Good b P A.norm → tag A=t → Rel M U A := by
    by_cases h : ∃ A : Eis, Good b P A.norm ∧ tag A=t
    · obtain ⟨U,hu,ht⟩ := h
      refine ⟨U,hu,?_⟩
      intro A _ ha
      have he : tag U=tag A := ht.trans ha.symm
      exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst he),
        (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd he)⟩
    · exact ⟨1,by rw [map_one];exact Good.one _ _,fun A ha he => (h ⟨A,ha,he⟩).elim⟩
  choose U hu hc using sel
  let v (t : ZMod M × ZMod M) := (U t).norm
  exact ⟨∏ t, v t,Finset.prod_induction v (Good b P) (fun _ _ => Good.mul) (Good.one _ _)
    (fun t _ => hu t),fun A ha => ⟨U (tag A),hu _,Finset.dvd_prod_of_mem v (Finset.mem_univ _),
      hc _ A ha rfl⟩⟩

theorem Supply.correct (s : Supply b P M d) (r : Range b P M)
    (ha : Good b P A.norm) (hb : Good b P B.norm) :
    ∃ U : Eis, Good b P U.norm ∧ U.norm∣d ∧ Rel M (A*U) B := by
  obtain ⟨V,hv,he⟩ := inverse r ha
  obtain ⟨U,hu,hd,ht⟩ := s.covers (V*B) (by rw [map_mul];exact hv.mul hb)
  refine ⟨U,hu,hd,((Rel.refl A).mul ht).trans ?_⟩
  rw [←mul_assoc]
  simpa using he.mul (Rel.refl B)

#print axioms supply
#print axioms Supply.correct

end ThreeCubesResearch.ResidualTransfer
