import HBMTranslatedHeckeSharpTransfer
import HBMTranslatedHeckeSharpRate
import HBMTranslatedHeckePrincipalTestPNT

/-! Sharp prime-ideal-power counting with a de la Vallée Poussin error, uniformly in omitted ideals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalSharpPNT
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePerronTest
  HBMTranslatedHeckeSharpTransfer HBMTranslatedHeckeSharpWeight HBMTranslatedHeckeSharpRate
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ (Q : NZ K) (H : ℝ),H₀≤H → (norm K Q:ℝ)≤Real.exp H →
      let X:=Real.exp (H^2)
      ‖sharp (imprimitive Q.val 1) X-(X:ℂ)‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,Bp,cp,base,all⟩ := HBMTranslatedHeckePrincipalTestPNT.uniform deg
  let d:=min 1 (c/2)
  have dp : 0<d := lt_min zero_lt_one (by positivity)
  have ds : d≤1 := min_le_left _ _
  have dc : 2*d≤c := by linarith [min_le_right (1:ℝ) (c/2)]
  have l0 : 0≤loss d := by unfold loss;have:=Real.log_nonneg (show (1:ℝ)≤2 by norm_num);positivity
  refine ⟨2*(B+loss d),d/2,H₀,by linarith,by positivity,base,?_⟩
  intro Q H large level;dsimp only
  let X:=Real.exp (H^2)
  let b:=Real.exp (-d*H)
  let a:=imprimitive Q.val 1
  have h1:=base.trans large
  have hp:=zero_lt_one.trans_le h1
  have x1 : 1≤X := Real.one_le_exp (sq_nonneg H)
  have bp : 0<b := Real.exp_pos _
  have b1 : b≤1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos dp hp])
  let T:=test b bp b1
  let M:=(1+b/2)*X-1
  have s := all Q b bp b1 H large level
  change ‖primeSum T a X-((b*M:ℝ):ℂ)‖≤_ at s
  rw [Complex.ofReal_mul] at s
  have e := error a (omitted_norm _ 1) x1 bp b1
  rw [deg,Nat.cast_ofNat] at e
  have tri : b*‖sharp a X-(M:ℂ)‖≤‖primeSum T a X-(b:ℂ)*(M:ℂ)‖+‖primeSum T a X-(b:ℂ)*sharp a X‖ := by
    have eq : (b:ℂ)*(sharp a X-(M:ℂ))=(primeSum T a X-(b:ℂ)*(M:ℂ))-(primeSum T a X-(b:ℂ)*sharp a X) := by ring
    calc
      _ = ‖(b:ℂ)*(sharp a X-(M:ℂ))‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
      _ = _ := congrArg (fun z : ℂ => ‖z‖) eq
      _ ≤ _ := norm_sub_le _ _
  have estimate : ‖sharp a X-(M:ℂ)‖≤B*Real.exp (H^2-c*H)/b+(b*X+1)*3*Real.log (2*X) := by
    apply le_of_mul_le_mul_left (a:=b)
    · apply (tri.trans (add_le_add s e)).trans_eq
      field_simp [bp.ne']<;>ring
    · exact bp
  let U:=B*Real.exp (H^2-c*H)/b+(b*X+1)*3*Real.log (2*X)
  have xp:=zero_lt_one.trans_le x1
  have lg : 1≤Real.log (2*X) := by
    rw [Real.log_mul (by norm_num) xp.ne',show Real.log X=H^2 from Real.log_exp _]
    linarith [one_le_pow₀ h1 (n:=2),Real.log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have extra : ‖(M:ℂ)-(X:ℂ)‖≤U := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (abs_le.2 (show -(b*X+1)≤M-X ∧ M-X≤b*X+1 by dsimp [M];constructor<;>nlinarith [mul_nonneg bp.le xp.le])).trans
    change _≤B*Real.exp (H^2-c*H)/b+(b*X+1)*3*Real.log (2*X)
    have r : (b*X+1)*3*1≤(b*X+1)*3*Real.log (2*X) := mul_le_mul_of_nonneg_left lg (by positivity)
    linarith [show 0≤B*Real.exp (H^2-c*H)/b by positivity,mul_nonneg bp.le xp.le]
  have opt:=rate Bp.le dp ds dc h1
  change ‖sharp a X-(X:ℂ)‖≤_
  calc
    _ ≤ ‖sharp a X-(M:ℂ)‖+‖(M:ℂ)-(X:ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ U+U := add_le_add estimate extra
    _ ≤ (B+loss d)*Real.exp (H^2-d/2*H)+(B+loss d)*Real.exp (H^2-d/2*H) := add_le_add opt opt
    _ = _ := by ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckePrincipalSharpPNT
