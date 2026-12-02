import HBMTranslatedHeckeRestrictedOrbit
import HBMTranslatedHeckeCRTMean
import HBMTranslatedHeckeTransportLattice
import HBMTranslatedHeckePositivePeriodicVolume
import HBMTranslatedHeckeFrequencyGrowth

/-! Every class has a cubic volume. Imposing any coprime-index ideal
divisor divides that same volume by its norm, for all finite and infinite phases. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFilteredClassVolume
open NumberField NumberField.Units Finset HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeWeight HBMTranslatedHeckeResidueGrid
  HBMTranslatedHeckePositiveSaving HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeEmbeddingChart
  HBMTranslatedHeckeClass HBMTranslatedHeckePeriodicAngularVolume HBMTranslatedHeckeFrequencyGrowth
  HBMTranslatedHeckeAllClassUniform HBMTranslatedSmallCRT
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

set_option backward.isDefEq.respectTransparency false in
theorem classes (e : J.val≃ₗ[ℤ]Vec) (deg : Module.finrank ℚ K=3) :
    ∃ C : ℝ,0≤C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),∃ M : ℂ,∀ (A : NZ K),
      q.Coprime (norm K A) → ∀ (Y : ℝ),(q:ℝ)*norm K A≤Y →
      ‖count J (fun I => if A∣I then amplitude (modulus (K:=K) q).val ν I else 0) Y-
        (M/(norm K A:ℂ))*(Y:ℂ)^3‖≤C*q*(norm K A)*(1+‖t‖)*Y^2 := by
  obtain ⟨L,δ,D,dp,hd,all⟩:=HBMTranslatedHeckePositivePeriodicVolume.volume e
  let G:=L+(∑ w,HBMTranslatedHeckeUniformClassSaving.cap w*size e w)/δ
  let C:=2*343*(G:ℝ)*D^2
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro q inst ql χ t ν r
  let Q:=modulus (K:=K) q
  obtain ⟨α,ca⟩:=HBMTranslatedHeckeRegularBase.exists_regular J Q (proper q ql)
  obtain ⟨c,hc,eq⟩:=HBMTranslatedHeckeRestrictedOrbit.restricted (deg ▸ (by decide : Odd 3)) Q χ t ν r α ca
  obtain ⟨V,vol⟩:=all (-t)
  let w (a : Fin 3→ZMod q):=χ (grid q e α ca a)
  have un (a) : ‖w a‖≤1:=unit_bound q e α ca χ a
  let b : ℂ:=c*((torsionOrder K:ℂ)/2)
  have τ : 1≤(torsionOrder K:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (torsionOrder_ne_zero K)
  have nb : ‖b‖=(torsionOrder K:ℝ)/2 := by dsimp [b];rw [norm_mul,hc,one_mul,norm_div];norm_num
  have bn : b≠0 := norm_pos_iff.1 (by rw [nb];linarith)
  let M:=mean q w*V/b
  refine ⟨M,?_⟩
  intro A cop Y qy
  let m:=norm K A
  have mpos : 0< m :=positive A
  let _ : NeZero m := ⟨mpos.ne'⟩
  let sub:=HBMTranslatedHeckeTransportLattice.inside e A
  have ix : sub.index=m:=HBMTranslatedHeckeTransportLattice.index e A
  let W:=HBMTranslatedHeckeCRTMean.cut sub cop w
  have unW:=HBMTranslatedHeckeCRTMean.bound sub cop un
  have fin:=vol (q*m) W unW Y (by exact_mod_cast qy)
  have ex (x : J.val) : W (residue (q*m) (e x))=
      (if x.val∈J.val*A.val then χ (scalar Q.val α ca x) else 0) := by
    dsimp only [W]
    rw [HBMTranslatedHeckeCRTMean.evaluate sub cop ix,HBMTranslatedHeckeTransportLattice.mem]
    dsimp only [w];erw [HBMTranslatedHeckeResidueGrid.evaluate q e α ca x];rfl
  have main : mean (q*m) W=mean q w/(m:ℂ):=HBMTranslatedHeckeCRTMean.exact_mean sub cop ix w
  simp_rw [ex] at fin
  erw [eq A Y,main] at fin
  let S:=count J (fun I => if A∣I then amplitude Q.val ν I else 0) Y
  have factor : c*(S*((torsionOrder K:ℂ)/2))-mean q w/(m:ℂ)*V*(Y:ℂ)^3=
      b*(S-M/(m:ℂ)*(Y:ℂ)^3) := by dsimp only [M];field_simp [bn];dsimp [b];ring
  change ‖c*(S*((torsionOrder K:ℂ)/2))-mean q w/(m:ℂ)*V*(Y:ℂ)^3‖≤_ at fin
  rw [factor,norm_mul,nb,Nat.cast_mul] at fin
  let T : ℝ≥0:=1+‖t‖₊
  have t1 : 1≤T:=le_self_add
  have freq : L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ≤T*G := by
    have sc : (∑ w,‖frequencies K (-t) w‖₊*size e w)≤T*∑ w,HBMTranslatedHeckeUniformClassSaving.cap w*size e w := by
      rw [Finset.mul_sum];apply sum_le_sum;intro w _
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (frequencies_bound t w) (by exact bot_le)
    dsimp only [G];rw [mul_add,←mul_div_assoc]
    exact add_le_add (le_mul_of_one_le_left (by exact bot_le) t1) (div_le_div_of_nonneg_right sc (by exact bot_le))
  have fr : ((L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ:ℝ≥0):ℝ)≤(1+‖t‖)*(G:ℝ) := by exact_mod_cast freq
  have more := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fr (by norm_num : (0:ℝ)≤343))
    (show 0≤(q:ℝ)*m by positivity)) (sq_nonneg (D*Y))
  have g0:=norm_nonneg (S-M/(m:ℂ)*(Y:ℂ)^3)
  have lower:=mul_nonneg (sub_nonneg.2 τ) g0
  change ‖S-M/(m:ℂ)*(Y:ℂ)^3‖≤C*q*m*(1+‖t‖)*Y^2
  dsimp only [C];nlinarith [fin.trans more]

#print axioms classes
end ThreeCubesResearch.HBMTranslatedHeckeFilteredClassVolume
