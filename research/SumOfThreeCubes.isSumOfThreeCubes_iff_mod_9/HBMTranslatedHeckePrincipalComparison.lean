import HBMTranslatedHeckeEulerTwoPoint
import HBMTranslatedHeckePoleBound
import HBMTranslatedHeckePrimeDivergence

/-! The ratio of two principal Euler products at real arguments is bounded
by the corresponding Dedekind zeta ratio uniformly in every omitted modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalComparison
open Complex NumberField Filter Set HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeEulerTwoPoint HBMTranslatedHeckeEuler HBMTranslatedHeckeWeight HBMTranslatedHeckePoleBound
open scoped nonZeroDivisors Classical Topology
variable {K : Type*} [Field K] [NumberField K]

def principal (Q : Ideal (𝓞 K)) (x : ℝ) := ‖productValue (imprimitive Q 1) x‖

theorem positive (Q : Ideal (𝓞 K)) {x : ℝ} (hx : 1<x) : 0<principal Q x :=
  norm_pos_iff.2 (euler _ (omitted_norm Q 1) (s:=(x:ℂ)) hx).2

theorem full {x : ℝ} (hx : 1<x) : principal (K:=K) ⊤ x=‖dedekindZeta K x‖ := by
  exact congrArg norm (HBMTranslatedHeckePrimeDivergence.principal hx)

theorem eighth (Q : Ideal (𝓞 K)) (x : ℝ) : weighted Q 1 x 0=(principal Q x)^8 := by
  unfold weighted principal
  rw [one_pow]
  simp only [ofReal_zero,mul_zero,add_zero,norm_mul,norm_pow]
  ring

theorem local_compare (Q : Ideal (𝓞 K)) {x x' : ℝ} (hx : 1<x) (xx : x≤x') (P : PrimeIdeals K) :
    score Q 1 x 0 P-score Q 1 x' 0 P ≤ score ⊤ 1 x 0 P-score ⊤ 1 x' 0 P := by
  by_cases good : P.val.val⊔Q=⊤
  · simp only [score,imprimitive,good,sup_top_eq,if_true,localTerm]
    rfl
  · have e (u : ℝ) : score Q 1 u 0 P=0 := by simp [score,localTerm,imprimitive,good]
    rw [e,e,sub_self,sub_nonneg]
    exact score_anti ⊤ 1 hx xx 0 P

theorem ratio (Q : Ideal (𝓞 K)) {x x' : ℝ} (hx : 1<x) (xx : x≤x') :
    principal Q x/principal Q x'≤principal (K:=K) ⊤ x/principal (K:=K) ⊤ x' := by
  have h (I : Ideal (𝓞 K)) (s : ℝ) (hs : 1<s) := weighted_eq I 1 hs 0
  have hx' := hx.trans_le xx
  have s (I : Ideal (𝓞 K)) : Summable (fun P => score I 1 x 0 P-score I 1 x' 0 P) :=
    (h I x hx).1.sub (h I x' hx').1
  have le := (s Q).tsum_le_tsum (local_compare Q hx xx) (s ⊤)
  have b (I : Ideal (𝓞 K)) :
      Real.exp (∑' P,(score I 1 x 0 P-score I 1 x' 0 P))=(principal I x/principal I x')^8 := by
    rw [(h I x hx).1.tsum_sub (h I x' hx').1,Real.exp_sub,←(h I x hx).2,←(h I x' hx').2,
      eighth,eighth,div_pow]
  have e := Real.exp_le_exp.2 le
  rw [b,b] at e
  by_contra! lt
  exact (not_lt_of_ge e) (pow_lt_pow_left₀ lt (div_nonneg (positive ⊤ hx).le (positive ⊤ hx').le) (by decide))

theorem pole_strip (K : Type*) [Field K] [NumberField K] : ∃ ε : ℝ,0<ε ∧
    ∀ (Q : Ideal (𝓞 K)) (x x' : ℝ),1<x → x≤x' → x'<1+ε →
      principal Q x/principal Q x'≤(5/4)*((x'-1)/(x-1)) := by
  let A:=dedekindZeta_residue K
  have ap : 0<A := dedekindZeta_residue_pos K
  have z := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have limits : ∀ᶠ x : ℝ in 𝓝[>] 1,9/10*A≤(x-1)*principal (K:=K) ⊤ x ∧
      (x-1)*principal (K:=K) ⊤ x≤11/10*A := by
    have l := z.eventually_const_le (show 9/10*A<‖(dedekindZeta_residue K:ℂ)‖ by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap];linarith)
    have u := z.eventually_le_const (show ‖(dedekindZeta_residue K:ℂ)‖<11/10*A by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap];linarith)
    filter_upwards [l,u,self_mem_nhdsWithin] with x lo hi xp
    have x1 : 1<x := xp
    rw [full x1]
    simpa only [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 x1)] using And.intro lo hi
  obtain ⟨b,bl,bt⟩ := (nhdsGT_basis (1:ℝ)).mem_iff.1 limits
  refine ⟨b-1,sub_pos.2 bl,?_⟩
  intro Q x x' hx xx hi
  apply (ratio Q hx xx).trans
  have xb : x'<b := by linarith
  have p1 := (bt (show x∈Ioo 1 b from ⟨hx,xx.trans_lt xb⟩)).2
  have p2 := (bt (show x'∈Ioo 1 b from ⟨hx.trans_le xx,xb⟩)).1
  apply (div_le_iff₀ (positive ⊤ (hx.trans_le xx))).2
  rw [mul_div_assoc',div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.2 hx)).2
  nlinarith

#print axioms ratio
#print axioms pole_strip
end ThreeCubesResearch.HBMTranslatedHeckePrincipalComparison
