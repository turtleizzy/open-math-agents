import Dec27TransferLift

/-! Products of cubic differences, with optional exact division at three. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

inductive Made (b : ℤ) : Eis → Prop
  | step {A B C : Eis} {g : ℤ} (hg : g=1 ∨ g=3) (e : D b A B=(g:Eis)*C) : Made b C
  | mul {A B : Eis} (ha : Made b A) (hb : Made b B) : Made b (A*B)

variable {b d c : ℤ} {P M : ℕ} {A B C : Eis}

theorem Free.of_dvd (hd : Free P d) (h : c∣d) : Free P c :=
  fun p hp le e => hd p hp le (dvd_trans e h)

theorem Made.diff (b : ℤ) (A B : Eis) : Made b (D b A B) :=
  .step (A:=A) (B:=B) (g:=1) (Or.inl rfl) (by simp)

theorem Made.cube (b a : ℤ) : Made b ((a:Eis)^3) := by
  simpa [D] using Made.diff b (a:Eis) 0

theorem Made.one (b : ℤ) : Made b 1 := by simpa using Made.cube b 1

theorem Made.lift (r : Range b P M) (h : Made b C) (hu : Free P C.norm) :
    ∃ T : Eis, Good b P T.norm ∧ Rel M T C := by
  induction h with
  | step hg e =>
    obtain ⟨T,hT,hc,_⟩ := lift_good r hg hu (by rw [e]; exact Rel.refl _)
    exact ⟨T,hT,hc⟩
  | mul ha hb ia ib =>
    rw [map_mul] at hu
    obtain ⟨V,hv,cv⟩ := ia (hu.of_dvd (dvd_mul_right _ _))
    obtain ⟨W,hw,cw⟩ := ib (hu.of_dvd (dvd_mul_left _ _))
    exact ⟨V*W,by rw [map_mul];exact hv.mul hw,cv.mul cw⟩

theorem f_scalar (T : Eis) (t : ℤ) : f ((t:Eis)^3*T)=t^9*f T := by
  simp [f,pow_succ]
  ring

#print axioms Made.lift

end ThreeCubesResearch.ResidualTransfer
