import HBMTranslatedHeckeExceptionalCapture
import HBMTranslatedHeckeNearUniqueness
import HBMTranslatedHeckeGlobalConjugation

/-! A complete logarithmic zero-free alternative for each real ideal
character with nonprincipal finite part: the entire region contains
at most one zero, and any such zero is real and simple. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRealExceptionalAlternative
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeContourDisk HBMTranslatedHeckeNearFactors HBMTranslatedHeckeRealHigh
  HBMTranslatedHeckeQuadraticEuler HBMTranslatedHeckeExceptionalCapture
  HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate HBMTranslatedHeckeEulerCenter
open scoped Classical nonZeroDivisors ComplexConjugate
variable {K : Type*} [Field K] [NumberField K]

def strip (c : ℝ) (q : ℕ) [NeZero q] (t : Fin (rank K)→ℝ) (s : ℂ) :=
  1-c/(1+Real.log (conductor (K:=K) q t s.im)) ≤ s.re

theorem alternative (deg : Module.finrank ℚ K=3) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : Char K) (_ : ν^2=1)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),
      let L:=global (modulus (K:=K) q).val ν
      (∀ z : ℂ,strip (K:=K) c q t z → L z=0 → z.im=0 ∧ meromorphicOrderAt L z=1) ∧
      (∀ z w : ℂ,strip (K:=K) c q t z → strip (K:=K) c q t w → L z=0 → L w=0 → z=w) := by
  obtain ⟨c,cp,all⟩:=capture deg
  obtain ⟨A,a1,data⟩:=HBMTranslatedHeckeContourDisk.data deg
  refine ⟨c,cp,?_⟩
  intro q inst ql χ cn t ν real r L
  let Q:=(modulus (K:=K) q).val
  let f:=translated Q ν 0
  let u (s : ℂ):=s-5/4
  have hcenter : center 0=(5/4:ℂ) := by simp [HBMTranslatedHeckeEulerCenter.center]
  obtain ⟨η,ep,one,loc⟩:=all q ql χ cn t ν real r
  obtain ⟨M,mp,af,fz,_,_,_⟩:=data q ql χ cn t ν r 0
  have point (s : ℂ) : (s.re:ℂ)+I*s.im=s := by rw [mul_comm,Complex.re_add_im]
  have info (s : ℂ) (st : strip (K:=K) c q t s) (zs : L s=0) :
      ‖u s+1/4‖≤η/16 ∧ ‖u s+1/4‖≤1/16 ∧ f (u s)=0 := by
    have h:=loc s.re s.im st (by rw [point];exact zs)
    change distanceFromOne s.re s.im≤η/16 ∧ distanceFromOne s.re s.im≤1/16 at h
    unfold distanceFromOne at h
    rw [point] at h
    have eq : u s+1/4=s-1 := by dsimp [u];ring
    rw [eq]
    refine ⟨h.1,h.2,?_⟩
    dsimp only [f,translated];rw [hcenter,show (5/4:ℂ)+u s=s by dsimp [u];ring];exact zs
  have unique (z w : ℂ) (hz : strip (K:=K) c q t z) (hw : strip (K:=K) c q t w) (zz : L z=0) (zw : L w=0) : z=w := by
    obtain ⟨zn,zs,zu⟩:=info z hz zz;obtain ⟨wn,ws,wu⟩:=info w hw zw
    exact sub_left_inj.1 (HBMTranslatedHeckeNearUniqueness.unique af fz one zn wn zs ws zu wu)
  refine ⟨?_,unique⟩
  intro z hz zz
  have st : strip (K:=K) c q t (conj z) := by
    simpa [strip,HBMTranslatedHeckeRealHigh.conductor,HBMTranslatedHeckePolynomialWidth.parameter,HBMTranslatedHeckePrincipalLandau.parameter] using hz
  have zc : L (conj z)=0 := by
    change global Q ν (conj z)=0;rw [HBMTranslatedHeckeGlobalConjugation.reflection Q ν real,show global Q ν z=0 from zz,map_zero]
  have same:=unique z (conj z) hz st zz zc
  have realz:=congrArg Complex.im same
  refine ⟨by simp at realz;linarith,?_⟩
  obtain ⟨zn,zs,zu⟩:=info z hz zz
  have s:=HBMTranslatedHeckeNearUniqueness.simple af fz one zn zs zu
  obtain ⟨root,_⟩:=HBMTranslatedHeckeNearUniqueness.root af fz zs zu
  have cr:=count_order af fz (u z) (mem_inner root)
  have nn:=nonnegative af (u z)
  change (zeros f (u z)).toNat=1 at s
  have o : zeros f (u z)=1 := by omega
  have so : meromorphicOrderAt f (u z)=1 := by rw [←cr];exact_mod_cast o
  have eq : f=(fun w => L (w+5/4)) := by
    funext w;dsimp only [f,translated];rw [hcenter,add_comm]
  rw [eq,meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt] at so
  simpa [u] using so

#print axioms alternative
end ThreeCubesResearch.HBMTranslatedHeckeRealExceptionalAlternative
