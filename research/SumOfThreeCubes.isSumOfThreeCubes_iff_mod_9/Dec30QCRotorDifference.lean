import Dec30QCRotorPair

/-! The differences of restricted returns contain every character. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Vis.diff_at (hx : Law P x) (hn : ¬Special P x) (hk : 0 < k) (a : G) (t : T) :
    ∃ y z : X, Vis P k x y ∧ Vis P k x z ∧ (y-z) a = t := by
  choose g h eg eh e using fun n => P.pair_at hk (tol_pos n) a hx hn t
  obtain ⟨⟨y,z⟩,f,hf,lim⟩ := CompactSpace.tendsto_subseq
    (fun i => (sh (k • g i) x, sh (k • h i) x))
  have y1 : Tendsto (fun i => sh (k • g (f i)) x) atTop (𝓝 y) :=
    (continuous_fst.tendsto _).comp lim
  have z1 : Tendsto (fun i => sh (k • h (f i)) x) atTop (𝓝 z) :=
    (continuous_snd.tendsto _).comp lim
  refine ⟨y,z,Vis.of_seq (g ∘ f) ((vanishing eg).comp hf.tendsto_atTop) y1,
    Vis.of_seq (h ∘ f) ((vanishing eh).comp hf.tendsto_atTop) z1,?_⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (y1.sub z1) a)
    ((converge e).comp hf.tendsto_atTop)

theorem Vis.diff (hx : Law P x) (hn : ¬Special P x) (hk : 0 < k) (hy : Law P y) :
    ∃ z : X, Vis P k x z ∧ Vis P k x (z+y) := by
  let A : Set X := {z | Vis P k x z}
  let f : X × X → X := fun q => q.1-q.2
  have hc : IsCompact A := (Vis.closed P k x).isCompact
  have hl : ∀ v ∈ f '' (A ×ˢ A), Law P v := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact ((show Vis P k x u from hu).law hx).sub ((show Vis P k x v from hv).law hx)
  have h : y ∈ f '' (A ×ˢ A) := by
    apply dense_members ((hc.prod hc).image (continuous_fst.sub continuous_snd)) hl _ hy
    intro a t ε he
    obtain ⟨u,v,hu,hv,e⟩ := Vis.diff_at hx hn hk a t
    exact ⟨u-v,⟨(u,v),⟨hu,hv⟩,rfl⟩,by rwa [e,dist_self]⟩
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := h
  refine ⟨v,hv,?_⟩
  rw [show v + f (u,v) = u by dsimp [f]; abel]
  exact hu

theorem Vis.string (hx : Law P x) (hk : 0 < k) (hy : Law P y) (hm : 0 < m)
    (per : Period m y) (none : ∀ z, Vis P k x z → ¬Special P z) (N : ℕ) :
    ∃ u : X, ∀ j ≤ N, Vis P k x (u + j • y) := by
  induction N with
  | zero => exact ⟨x,by intro j hj; simpa [Nat.eq_zero_of_le_zero hj] using Vis.refl P k x⟩
  | succ N ih =>
    obtain ⟨u,hu⟩ := ih
    have hv : Vis P k x u := by simpa using hu 0 (Nat.zero_le _)
    obtain ⟨v,h1,h2⟩ := Vis.diff (hv.law hx) (none u hv) (Nat.mul_pos hk hm) hy
    have hper : Period (k*m) y := by rw [mul_comm]; exact per.mul _
    refine ⟨v,fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · simpa [h] using hv.trans h1.stride
    · have e := (hu (j-1) (by omega)).trans (h2.translate hper (j-1)).stride
      rw [show v + y + (j-1) • y = v + j • y by
        rw [add_assoc,add_comm y,← succ_nsmul,Nat.sub_add_cancel h]] at e
      exact e

#print axioms Vis.diff
#print axioms Vis.string

end
end Rotor

end ThreeCubesResearch.QC
