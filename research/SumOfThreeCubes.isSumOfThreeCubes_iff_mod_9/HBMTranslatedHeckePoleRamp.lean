import HBMTranslatedHeckeSharpWeight

/-! Exact Mellin transform of the radial weight produced by a simple
pole. Its sharp-cutoff main term has an explicit polynomial formula. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePoleRamp
open Complex MeasureTheory HBMTranslatedHeckeRampMellin HBMTranslatedHeckeSharpWeight
open scoped Classical

theorem sub {f g : ℝ→ℂ} {s : ℂ} (a : MellinConvergent f s) (b : MellinConvergent g s) :
    MellinConvergent (fun x => f x-g x) s ∧ mellin (fun x => f x-g x) s=mellin f s-mellin g s := by
  constructor
  · unfold MellinConvergent;simp only [smul_sub];exact a.sub b
  · unfold mellin;simp only [smul_sub];rw [integral_sub a b]

def single (b x : ℝ) : ℂ := ((b:ℂ)/2) • ((x:ℂ)^(-1:ℂ) • ramp b x)-(1/2:ℂ) • ramp b x

theorem single_mellin {b : ℝ} (bp : 0<b) (s : ℂ) (sp : 1<s.re) :
    MellinConvergent (single b) s ∧ mellin (single b) s=(b:ℂ)^(s+1)/((s-1)*s*(s+1)) := by
  have rs : s+(-1)=s-1 := by ring
  have s0 : 0<s.re := zero_lt_one.trans sp
  have r0 : 0<(s+(-1)).re := by simp;linarith
  obtain ⟨a,ma⟩:=HBMTranslatedHeckeRampMellin.integral b bp (s+(-1)) r0
  obtain ⟨b0,mb⟩:=HBMTranslatedHeckeRampMellin.integral b bp s s0
  have c : MellinConvergent (fun x : ℝ => (x:ℂ)^(-1:ℂ) • ramp b x) s := MellinConvergent.cpow_smul.2 a
  obtain ⟨cv,ev⟩:=sub (c.const_smul ((b:ℂ)/2)) (b0.const_smul (1/2:ℂ))
  refine ⟨cv,?_⟩
  change mellin (fun x : ℝ => ((b:ℂ)/2) • ((x:ℂ)^(-1:ℂ) • ramp b x)-(1/2:ℂ) • ramp b x) s=_
  rw [ev,mellin_const_smul,mellin_const_smul,mellin_cpow_smul,ma,mb,show s+(-1)+1=s by ring,rs]
  have sn : s≠0 := by intro h;rw [h] at sp;norm_num at sp
  have pn : s+1≠0 := by intro h;have z:=congrArg Complex.re h;simp at z;linarith
  have mn : s-1≠0 := sub_ne_zero.2 (fun h => by rw [h] at sp;norm_num at sp)
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 bp.ne'),Complex.cpow_one]
  simp only [smul_eq_mul];field_simp [sn,pn,mn]<;>ring

def primitive (b x : ℝ) := single (1+b) x-single 1 x

theorem transform {b : ℝ} (bp : 0<b) (s : ℂ) (sp : 1<s.re) :
    MellinConvergent (primitive b) s ∧ mellin (primitive b) s=factor b s/(s-1) := by
  obtain ⟨a,ma⟩:=single_mellin (show 0<1+b by linarith) s sp
  obtain ⟨c,mc⟩:=single_mellin (b:=1) (by norm_num) s sp
  obtain ⟨v,w⟩:=sub a c
  refine ⟨v,?_⟩
  change mellin (fun x => single (1+b) x-single 1 x) s=_
  rw [w,ma,mc,Complex.ofReal_one,Complex.one_cpow,←sub_div,factor]
  rw [div_div];congr 1 <;> ring

theorem value {b X : ℝ} (bp : 0≤b) (x1 : 1≤X) :
    primitive b X⁻¹=((b*((1+b/2)*X-1):ℝ):ℂ) := by
  have xp:=zero_lt_one.trans_le x1
  have xn : (X:ℂ)≠0 := ofReal_ne_zero.2 xp.ne'
  have xi : X⁻¹≤1 := inv_le_one_of_one_le₀ x1
  unfold primitive single ramp
  rw [max_eq_right (by linarith : 0≤1+b-X⁻¹),max_eq_right (by linarith : 0≤1-X⁻¹),
    Complex.cpow_neg_one]
  push_cast;simp only [inv_inv,smul_eq_mul]
  field_simp [xn]<;>ring

#print axioms transform
#print axioms value
end ThreeCubesResearch.HBMTranslatedHeckePoleRamp
