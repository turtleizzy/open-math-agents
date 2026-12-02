import HBMTranslatedHeckePowerFiber
import HBMTranslatedHeckeSharpWeight

/-! Quantitative replacement of the uniform Mellin ramp by a sharp
cutoff, using the multiplicity of individual prime-power heights. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSharpTransfer
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckeVonMangoldt HBMTranslatedHeckeTentDegreeOne HBMTranslatedHeckePerronTest
  HBMTranslatedHeckeSharpWeight
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

def sharp (a : PrimeIdeals K→ℂ) (X : ℝ) := ∑ v∈box K ⌊X⌋₊,coefficient a v

theorem error (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {X b : ℝ} (x1 : 1≤X) (bp : 0<b) (b1 : b≤1) :
    ‖primeSum (test b bp b1) a X-(b:ℂ)*sharp a X‖≤b*(b*X+1)*Module.finrank ℚ K*Real.log (2*X) := by
  let Y:=(1+b)*X
  let T:=box K ⌊Y⌋₊
  let W:=T.filter (fun v => ¬ height v≤⌊X⌋₊)
  let f (v : Power K) := coefficient a v*shape b (height v/X)
  have xp := zero_lt_one.trans_le x1
  have xy : X≤Y := by dsimp [Y];nlinarith [mul_nonneg bp.le xp.le]
  have yy := xp.le.trans xy
  have inW (v : Power K) (hv : v∈W) : X<(height v:ℝ) ∧ (height v:ℝ)≤Y := by
    obtain ⟨ht,hl⟩ := mem_filter.1 hv
    exact ⟨(Nat.floor_lt xp.le).1 (lt_of_not_ge hl),(Nat.le_floor_iff yy).1 ((mem_box _ _).1 ht)⟩
  have inside : T.filter (fun v => height v≤⌊X⌋₊)=box K ⌊X⌋₊ := by
    ext v
    simp only [mem_filter,mem_box,T]
    exact and_iff_right_of_imp (fun h => h.trans (Nat.floor_mono xy))
  have flat_sum : (∑ v∈T.filter (fun v => height v≤⌊X⌋₊),f v)=(b:ℂ)*sharp a X := by
    rw [inside,sharp,mul_sum]
    apply sum_congr rfl;intro v hv
    have hx := (Nat.le_floor_iff xp.le).1 ((mem_box _ _).1 hv)
    rw [show f v=coefficient a v*shape b (height v/X) from rfl,flat bp.le ((div_le_one xp).2 hx),mul_comm]
  have eq : primeSum (test b bp b1) a X-(b:ℂ)*sharp a X=∑ v∈W,f v := by
    rw [primeSum,tsum_eq_sum (s:=T) (fun v out => by
      change coefficient a v*shape b (height v/X)=0
      have l : Y<(height v:ℝ) := (Nat.floor_lt yy).1 (lt_of_not_ge (mt (mem_box _ _).2 out))
      rw [HBMTranslatedHeckeSharpWeight.off bp.le ((le_div_iff₀ xp).2 l.le),mul_zero])]
    have e := sum_filter_add_sum_filter_not T (fun v => height v≤⌊X⌋₊) f
    rw [flat_sum] at e
    change (∑ v∈T,f v)-_=_
    linear_combination e.symm
  have up : Y≤2*X := by dsimp [Y];nlinarith [mul_nonneg (sub_nonneg.2 b1) xp.le]
  have lpos : 0≤Real.log (2*X) := Real.log_nonneg (by linarith)
  have bound (v : Power K) (hv : v∈W) : ‖f v‖≤Real.log (2*X)*b := by
    have n1 := norm_gt_one v.1
    have hh : norm K v.1.val≤height v := by
      simpa only [pow_one,height] using (pow_le_pow_right₀ (a:=norm K v.1.val) n1.le (show 1≤v.2+1 by omega))
    have lx := Real.log_le_log (show 0<(norm K v.1.val:ℝ) by exact_mod_cast (positive v.1.val))
      ((show (norm K v.1.val:ℝ)≤height v by exact_mod_cast hh).trans ((inW v hv).2.trans up))
    have ln : 0≤Real.log (norm K v.1.val) := Real.log_nonneg (by exact_mod_cast n1.le)
    dsimp only [f,coefficient];rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ln]
    exact mul_le_mul (by simpa using (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) (un v.1) : ‖a v.1‖^(v.2+1)≤1) ln).trans (by simpa using lx)) (HBMTranslatedHeckeSharpWeight.norm_le bp.le)
      (norm_nonneg _) lpos
  have ct := HBMTranslatedHeckePowerFiber.interval xp.le xy W inW
  rw [eq]
  calc
    _ ≤ ∑ v∈W,‖f v‖ := norm_sum_le _ _
    _ ≤ ∑ _v∈W,Real.log (2*X)*b := sum_le_sum bound
    _ = (W.card:ℝ)*(Real.log (2*X)*b) := by simp
    _ ≤ ((Y-X+1)*Module.finrank ℚ K)*(Real.log (2*X)*b) :=
      mul_le_mul_of_nonneg_right ct (mul_nonneg lpos bp.le)
    _ = _ := by dsimp [Y];ring

#print axioms error
end ThreeCubesResearch.HBMTranslatedHeckeSharpTransfer
