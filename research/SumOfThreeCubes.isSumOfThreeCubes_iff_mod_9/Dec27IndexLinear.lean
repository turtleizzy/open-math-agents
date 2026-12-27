import Mathlib

/-! A short representative for each projective plane point modulo a prime polynomial. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

noncomputable section
variable {K : Type*} [Field K] {p : K[X]} {m : ℕ}

theorem short_degree (f : degreeLT K (m+1)) : f.val.natDegree ≤ m := by
  by_cases h : f.val=0
  · simp [h]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp f.prop))

def constraint (p : K[X]) (m : ℕ) (a : Fin 3 → K[X]) :
    ((Fin 3 → degreeLT K (m+1)) × AdjoinRoot p) →ₗ[K] (Fin 3 → AdjoinRoot p) where
  toFun u i := AdjoinRoot.mk p (u.1 i).val-u.2*AdjoinRoot.mk p (a i)
  map_add' := by
    intro u v
    ext i
    simp [add_mul]; ring
  map_smul' := by
    intro r u
    ext i
    change (AdjoinRoot.mkₐ p) (r • (u.1 i).val) - (r • u.2)*AdjoinRoot.mk p (a i) =
      r • ((AdjoinRoot.mkₐ p) (u.1 i).val-u.2*AdjoinRoot.mk p (a i))
    rw [map_smul,smul_sub,smul_mul_assoc]

theorem short (hp : Irreducible p) (hm : m < p.natDegree)
    (hs : 2*p.natDegree < 3*(m+1)) (a : Fin 3 → K[X])
    (ha : ∃ i, ¬p ∣ a i) :
    ∃ (b : Fin 3 → K[X]) (u : AdjoinRoot p),
      (∀ i, (b i).natDegree ≤ m) ∧ (∃ i, ¬p ∣ b i) ∧
      ∀ i, AdjoinRoot.mk p (b i)=u*AdjoinRoot.mk p (a i) := by
  classical
  let : Fact (Irreducible p) := ⟨hp⟩
  let _ := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have hd : Module.finrank K (AdjoinRoot p)=p.natDegree := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have ht : Module.finrank K (degreeLT K (m+1))=m+1 := by
    rw [(degreeLTEquiv K (m+1)).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have hker : LinearMap.ker (constraint p m a) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    simp only [hd,ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  obtain ⟨⟨b,u⟩,hb,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have he : ∀ i, AdjoinRoot.mk p (b i).val=u*AdjoinRoot.mk p (a i) := by
    intro i
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hb) i)
  refine ⟨fun i => (b i).val,u,fun i => short_degree (b i),?_,he⟩
  by_contra! h
  have he0 : b=0 := by
    funext i
    apply Subtype.ext
    change (b i).val=0
    by_contra h0
    exact hm.not_ge ((natDegree_le_of_dvd (h i) h0).trans (short_degree (b i)))
  obtain ⟨i,hi⟩ := ha
  have hu : u=0 := by
    apply (mul_eq_zero.mp ((he i).symm.trans (AdjoinRoot.mk_eq_zero.mpr (h i)))).resolve_right
    exact fun e => hi (AdjoinRoot.mk_eq_zero.mp e)
  exact hn (Prod.ext he0 hu)

#print axioms short

end
end ThreeCubesResearch.CubicIndex
