import HBMTranslatedHeckeArchGridApprox

/-! A nonzero unit frequency takes a value outside every prescribed
finite root-of-unity subgroup, even in a fixed generator congruence class. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeArchPhaseSource
open NumberField NumberField.Units Complex Set Metric Filter HBMTranslatedIdealCounting HBMTranslatedSmallCRT
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeRiemannCells
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeLogOscillation
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem source (e : J.val≃ₗ[ℤ]Vec) (t : Fin (rank K)→ℝ) (nt : t≠0) (q k : ℕ) [NeZero q]
    (kp : 0<k) (r : Fin 3→ZMod q) :
    ∃ x : J.val,residue q (e x)=r ∧ archValue t (x.val:K)^k≠1 := by
  let a:=Real.pi/(k:ℝ)
  obtain ⟨u,nz,val⟩:=HBMTranslatedHeckeArchReach.reach e t nt a
  let H (x : Space):=phase (angle (form e) (frequencies K t) x)^k
  have hc : ContinuousAt H u := by
    have logs (w : InfinitePlace K) : ContinuousAt (fun x => Real.log ‖form e w x‖) u :=
      (Real.continuousAt_log (norm_ne_zero_iff.2 (nz w))).comp (f:=fun x => ‖form e w x‖) (lipschitz e w).continuous.continuousAt.norm
    have ang : ContinuousAt (angle (form e) (frequencies K t)) u := by
      change ContinuousAt (fun x => ∑ w,frequencies K t w*Real.log ‖form e w x‖) u
      fun_prop (disch := exact logs _)
    have pc : ContinuousAt phase (angle (form e) (frequencies K t) u) := by unfold phase;fun_prop
    exact (pc.comp ang).pow _
  have hu : H u≠1 := by
    dsimp only [H];rw [val,phase,←Complex.exp_nat_mul]
    have kn : (k:ℂ)≠0 := Nat.cast_ne_zero.2 kp.ne'
    have eq : (k:ℂ)*(I*(a:ℂ))=(Real.pi:ℂ)*I := by dsimp only [a];push_cast;field_simp
    rw [eq,Complex.exp_pi_mul_I];norm_num
  obtain ⟨n,z,np,rz,h⟩:=HBMTranslatedHeckeArchGridApprox.meet q r u (O:={x | H x≠1}) (hc.eventually_ne hu)
  refine ⟨e.symm z,by simpa using rz,?_⟩
  change archValue t (element e z)^k≠1
  rw [←actual_scaled e t (by exact_mod_cast np : (0:ℝ)<n) z]
  exact h

#print axioms source
end ThreeCubesResearch.HBMTranslatedHeckeArchPhaseSource
