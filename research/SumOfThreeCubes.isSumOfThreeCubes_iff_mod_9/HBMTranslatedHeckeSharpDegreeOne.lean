import HBMTranslatedHeckeSharpPrimePNT
import HBMTranslatedHeckeDegreeOnePrimePNT

/-! The sharp prime-ideal theorem restricted to absolute norms that
are prime rational integers. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSharpDegreeOne
open Finset NumberField NumberField.Units HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeVonMangoldt
  HBMTranslatedHeckeTentDegreeOne HBMTranslatedHeckeSharpTransfer HBMTranslatedHeckeEuler
  HBMTranslatedHeckeDegreeOnePrimePNT
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def prime (a : PrimeIdeals K→ℂ) (X : ℝ) :=
  ∑ v∈(box K ⌊X⌋₊).filter (fun v => (height v).Prime),coefficient a v

theorem transfer (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {X : ℝ} (xp : 0<X) :
    ‖sharp a X-prime a X‖≤((cutoff X).sqrt:ℝ)*Module.finrank ℚ K*Real.log (cutoff X) := by
  let B:=box K ⌊X⌋₊
  let bad:=B.filter (fun v => ¬(height v).Prime)
  have eq : sharp a X-prime a X=∑ v∈bad,coefficient a v := by
    have h := sum_filter_add_sum_filter_not B (fun v => (height v).Prime) (coefficient a)
    unfold sharp prime;change (∑ v∈B,coefficient a v)-(∑ v∈B.filter (fun v => (height v).Prime),coefficient a v)=_;linear_combination h.symm
  let ι:=index (K:=K)
  let U:=bad.map ι
  let phase (v : Ideal (𝓞 K)×ℕ) := if h : ∃ w : Power K,ι w=v then (a h.choose.1)^(h.choose.2+1) else 0
  have val (w : Power K) : phase (ι w)=(a w.1)^(w.2+1) := by
    have h : ∃ V : Power K,ι V=ι w := ⟨w,rfl⟩
    dsimp only [phase];rw [dif_pos h,ι.injective h.choose_spec]
  have nx : ⌊X⌋₊≤cutoff X := by
    exact_mod_cast (Nat.floor_le xp.le).trans ((le_mul_of_one_le_left xp.le (Real.one_le_exp (by norm_num : (0:ℝ)≤1))).trans (Nat.le_ceil _))
  have source (v : Ideal (𝓞 K)×ℕ) (hv : v∈U) : v.1.IsMaximal ∧ 0<v.2 ∧ v.1.absNorm^v.2≤cutoff X ∧ ¬(v.1.absNorm^v.2).Prime := by
    obtain ⟨w,hw,rfl⟩ := mem_map.1 hv
    exact ⟨w.1.property,Nat.succ_pos _,((mem_box _ _).1 (mem_filter.1 hw).1).trans nx,(mem_filter.1 hw).2⟩
  have pos : 0<cutoff X := Nat.ceil_pos.2 (mul_pos (Real.exp_pos _) xp)
  have h:=HBMTranslatedHeckePrimePowers.contribution pos U source phase (fun v hv => by
    obtain ⟨w,_,rfl⟩ := mem_map.1 hv;rw [val,norm_pow];exact pow_le_one₀ (norm_nonneg _) (un w.1))
  rw [eq];apply le_trans _ h;apply le_of_eq;congr 1
  rw [Finset.sum_map];apply sum_congr rfl;intro w hw
  change _=phase (ι w)*(Real.log (norm K w.1.val):ℂ)
  rw [val];unfold coefficient;ring

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (H : ℝ),H₀≤H → (q:ℝ)*(1+‖t‖)≤Real.exp H →
      ‖prime (imprimitive (modulus (K:=K) q).val ν) (Real.exp (H^2))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,h1,all⟩ := HBMTranslatedHeckeSharpPrimePNT.uniform deg
  have loss0 : 0≤loss := by
    have a : 1≤Real.exp 1+1 := by linarith [Real.exp_pos 1]
    unfold loss;have:=Real.log_nonneg a;positivity
  let d:=min c (1/4)
  refine ⟨B+loss,d,H₀,by linarith,lt_min cp (by norm_num),h1,?_⟩
  intro q inst ql χ nq t ν r H hh level
  let a:=imprimitive (modulus (K:=K) q).val ν
  let X:=Real.exp (H^2)
  have u := all q ql χ nq t ν r H hh level
  have b := transfer a (omitted_norm _ ν) (show 0<X from Real.exp_pos _)
  rw [deg] at b
  have tr:=b.trans (by simpa only [Nat.cast_ofNat] using composite_bound (h1.trans hh))
  have hp := (zero_le_one.trans h1).trans hh
  have ec : Real.exp (H^2-c*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_left c (1/4:ℝ)) hp]
  have ed : Real.exp (H^2-1/4*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_right c (1/4:ℝ)) hp]
  change ‖prime a X‖≤_
  have eq : prime a X=sharp a X-(sharp a X-prime a X) := by ring
  calc
    _ ≤ ‖sharp a X‖+‖sharp a X-prime a X‖ := by nth_rw 1 [eq];exact norm_sub_le _ _
    _ ≤ B*Real.exp (H^2-d*H)+loss*Real.exp (H^2-d*H) := add_le_add (u.trans (mul_le_mul_of_nonneg_left ec bp.le))
      (tr.trans (mul_le_mul_of_nonneg_left ed loss0))
    _ = _ := by ring

#print axioms transfer
#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeSharpDegreeOne
