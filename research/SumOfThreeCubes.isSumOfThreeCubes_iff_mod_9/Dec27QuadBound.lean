import Dec27QuadAux
import Dec27MxReachable

/-! At least one nonsquare outside any six exceptional elements.
The polynomial has degree at most six and a simple geometric root. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

theorem bound (f : K[X]) (a : K) (hm : p=2*m+1)
    (hp : 500<p) (hf : f≠0) (he : f.natDegree≤6)
    (ha : rootMultiplicity a f=1) (S : Finset K)
    (hs : ∀ y ∈ S, f.eval y ^ m = 1 ∧ y^p=y) :
    11*S.card ≤ 200+10*p := by
  obtain ⟨c,hc,hL⟩ := low_solution (p:=p) (a:=200) (b:=8) f a 1 m he rfl rfl
  let P := ∑ i, C (c i)*auxTerm p m a f i
  have hn : P≠0 := aux_ne a f hm (by omega) hf ha c hc
  have hd : P.natDegree≤200+10*p :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (deg_aux _ _ _ hm rfl he)
  refine le_trans (card_mul_le_natDegree_of_uniform_rootMultiplicity P hn _
    (by decide : 0<11) ?_) hd
  intro x hx'
  obtain ⟨hx,ex⟩ := hs x hx'
  have hfx : f.eval x≠0 := by
    intro h
    rw [h,zero_pow (show m≠0 by omega)] at hx
    exact zero_ne_one hx
  apply vanish (p:=p) hfx _ (by omega)
  intro k hk
  unfold P
  rw [op_iterate_sum]
  have hy := congrArg (eval x) (hL k hk)
  simp only [eval_finsetSum,eval_mul,eval_zero,eval_op_term f a 1 x k _ hx ex] at hy ⊢
  exact hy

theorem outside (ι : ZMod p →+* K) (hp : 500<p) (f : (ZMod p)[X])
    (he : f.natDegree≤6) (a : K) (ha : rootMultiplicity a (f.map ι)=1)
    (bad : Finset (ZMod p)) (hb : bad.card ≤ 6) :
    ∃ x : ZMod p, x ∉ bad ∧ ¬IsSquare (f.eval x) := by
  classical
  have hf : f.map ι≠0 := by intro e;simp [e] at ha
  have hfn : f≠0 := by intro e;apply hf;simp [e]
  let B := bad ∪ f.roots.toFinset
  have hb' := (Finset.card_union_le bad f.roots.toFinset).trans
    (Nat.add_le_add hb ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans he)))
  let S := Finset.univ \ B
  have hs : S.card+B.card=p := by
    rw [show S=Finset.univ \ B from rfl,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,ZMod.card]
  have hm : p=2*(p/2)+1 := by
    have := (Fact.out : p.Prime).eq_two_or_odd
    omega
  by_contra! no
  have z := bound (f.map ι) a hm hp hf (natDegree_map_le.trans he) ha (S.image ι)
    (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have h : x ∉ bad ∪ f.roots.toFinset := (Finset.mem_sdiff.mp hx).2
      rw [Finset.mem_union,not_or,Multiset.mem_toFinset,mem_roots hfn] at h
      have e := (ZMod.euler_criterion p (show f.eval x ≠ 0 from h.2)).mp (no x h.1)
      rw [eval_map_apply,←map_pow,←map_pow,e,map_one,ZMod.pow_card]
      exact ⟨rfl,rfl⟩)
  rw [Finset.card_image_of_injective _ ι.injective] at z
  change B.card ≤ 6+6 at hb'
  omega

#print axioms outside
end
end ThreeCubesResearch.CubicStep.Quad
