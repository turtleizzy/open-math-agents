import HBMTranslatedHeckeLatticeMainTerm
import HBMTranslatedHeckeRadialSaving
import HBMTranslatedHeckeRadialContinuity

/-! An unconditional cubic main term with quadratic remainder for
the genuine principal ideal count in each individual ideal class. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalClassVolume
open NumberField NumberField.Units NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives HBMTranslatedPrimitiveTriples
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeSmoothBlocks
  HBMTranslatedHeckeRadialSaving HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialContinuity
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem main (e : J.val≃ₗ[ℤ]Vec) :
    ∃ M : ℂ,∃ C : ℝ,0≤C ∧ ∀ Y : ℝ,1≤Y →
      ‖count J (fun _ => 1) Y-M*(Y:ℂ)^3‖≤C*Y^2 := by
  obtain ⟨F,L,δ,D,dp,d1,lip,amp,sup,sep,f0,vals⟩:=body_one e
  let V : ℂ := ∫ x,F x
  let n : ℝ := torsionOrder K
  have np : 0<n := by dsimp [n];exact_mod_cast Nat.pos_of_ne_zero (torsionOrder_ne_zero K)
  have nr : ‖(n:ℂ)‖=n := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos np]
  let M : ℂ := (D:ℂ)^3*V/(n:ℂ)
  let C : ℝ := 125*(L:ℝ)*D^2/n
  refine ⟨M,C,by dsimp [C];positivity,?_⟩
  intro Y y1
  have yp:=zero_lt_one.trans_le y1
  have dy:=one_le_mul_of_one_le_of_one_le d1 y1
  let H (x : J.val) := F (scaled (D*Y) (e x))
  have zeroH : H 0=0 := by
    have z : scaled (D*Y) (e (0:J.val))=0 := by ext i;simp [scaled]
    dsimp only [H];rw [z,f0]
  have supp : Function.support H⊆{x : J.val | x.val≠0} := by
    intro x nx eq;exact nx ((congrArg H (Subtype.ext eq : x=0)).trans zeroH)
  have eq : (∑' z : Vec,F (scaled (D*Y) z))=count J (fun _ => 1) Y*(n:ℂ) := by
    rw [←e.toEquiv.tsum_eq (fun z => F (scaled (D*Y) z))]
    change (∑' x : J.val,H x)=_
    rw [←tsum_subtype_eq_of_support_subset supp]
    apply Eq.trans _ (original J Y (fun _ => 1))
    apply tsum_congr;intro x
    dsimp only [H];rw [vals yp x,weights,one_mul,Complex.ofReal_mul]
  have l:=HBMTranslatedHeckeLatticeMainTerm.main F lip sup dy
  rw [eq] at l
  change ‖count J (fun _ => 1) Y*(n:ℂ)-((D*Y)^3:ℝ) • V‖≤_ at l
  have nn : (n:ℂ)≠0 := Complex.ofReal_ne_zero.2 np.ne'
  have prod : (count J (fun _ => 1) Y-M*(Y:ℂ)^3)*(n:ℂ)=
      count J (fun _ => 1) Y*(n:ℂ)-((D*Y)^3:ℝ) • V := by
    rw [Complex.real_smul];dsimp [M];push_cast;field_simp<;>ring
  have bound : ‖count J (fun _ => 1) Y-M*(Y:ℂ)^3‖*n≤125*(L:ℝ)*(D*Y)^2 := by
    rw [←nr,←norm_mul,prod];exact l
  dsimp only [C]
  calc
    _ ≤ 125*(L:ℝ)*(D*Y)^2/n := (le_div_iff₀ np).2 bound
    _ = _ := by ring

#print axioms main
end ThreeCubesResearch.HBMTranslatedHeckePrincipalClassVolume
