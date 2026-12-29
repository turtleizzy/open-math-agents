import Dec29BallNormBase
import Mathlib.LinearAlgebra.Dimension.Finite

/-! A finite algebra with two generators whose images in the special fiber are scalars. -/
namespace ThreeCubesResearch.BallNorm

open Module

variable {O A k : Type*} [CommRing O] [Nontrivial O] [CommRing A]
    [Field k] [Algebra O A] [Algebra O k] [Free O A]

theorem thin {r v : A} (h : Algebra.adjoin O ({r,v} : Set A)=⊤)
    (hr : ∃ a : k, (Algebra.TensorProduct.includeRight (A:=k) (R:=O)) r =
        algebraMap k (TensorProduct O k A) a)
    (hv : ∃ b : k, (Algebra.TensorProduct.includeRight (A:=k) (R:=O)) v =
        algebraMap k (TensorProduct O k A) b) :
    finrank O A ≤ 1 := by
  let B := TensorProduct O k A
  let f : A →ₐ[O] B := Algebra.TensorProduct.includeRight
  have hx (x : A) : ∃ a : k, f x = algebraMap k B a := by
    have hh : x ∈ Algebra.adjoin O ({r,v} : Set A) := by rw [h]; trivial
    induction hh using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with e|e
      · rw [e]
        exact hr
      rw [Set.mem_singleton_iff.mp e]
      exact hv
    | algebraMap a =>
      exact ⟨algebraMap O k a, (f.commutes a).trans (IsScalarTower.algebraMap_apply O k B a)⟩
    | add x y _ _ ih jh =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := jh
      exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
    | mul x y _ _ ih jh =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := jh
      exact ⟨a*b,by rw [map_mul,ha,hb,map_mul]⟩
  have hd : finrank k B=finrank O A := finrank_baseChange
  rw [← hd]
  apply finrank_le_one (1:B)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,zero_smul _ _⟩
  | tmul c a =>
    obtain ⟨b,hb⟩ := hx a
    refine ⟨c*b,?_⟩
    rw [mul_smul,← Algebra.algebraMap_eq_smul_one,← hb]
    have hsm := TensorProduct.smul_tmul' (R:=O) c (1:k) a
    rw [smul_eq_mul,mul_one] at hsm
    exact hsm
  | add x y ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by rw [add_smul,ha,hb]⟩

#print axioms thin

end ThreeCubesResearch.BallNorm
