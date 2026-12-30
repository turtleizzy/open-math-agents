import Dec30QCRotorSpecial

/-! An obstruction to non-real differences approaching a periodic character. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


structure ClosedNear (P : Base) (E : Set X) : Prop where
  law : ∀ x ∈ E, Law P x
  stable : ∀ f : ℕ → X, (∀ i, f i ∈ E) → ∀ g : ℕ → G,
    Tendsto (fun i => P.w (g i)) atTop (𝓝 0) → ∀ y : X,
    Tendsto (fun i => sh (g i) (f i)) atTop (𝓝 y) → y ∈ E

variable {E : Set X}

theorem ClosedNear.compact (h : ClosedNear P E) : IsCompact E := by
  apply IsClosed.isCompact
  rw [← isSeqClosed_iff_isClosed]
  intro f y hf hy
  exact h.stable f hf (fun _ => 0) (by simp) y (by simpa using hy)

theorem ClosedNear.vis (h : ClosedNear P E) (hx : x ∈ E) (hv : Vis P k x y) : y ∈ E := by
  obtain ⟨u,h1,h2⟩ := hv.seq
  exact h.stable (fun _ => x) (fun _ => hx) (fun i => k • u i) h1 y h2

theorem ClosedNear.full (h : ClosedNear P E)
    (hd : ∀ a : G, ∀ t : T, ∀ ε > (0:ℝ), ∃ x ∈ E, ∃ g : G,
      |P.w g| < ε ∧ dist (sh g x a) t < ε)
    (hy : Law P y) : y ∈ E := by
  apply dense_members h.compact h.law _ hy
  intro a t ε he
  choose f hf g hg hd' using fun i => hd a t _ (tol_pos i)
  obtain ⟨z,u,hu,lim⟩ := CompactSpace.tendsto_subseq (fun i => sh (g i) (f i))
  refine ⟨z,h.stable (f ∘ u) (fun j => hf (u j)) (g ∘ u)
    ((vanishing hg).comp hu.tendsto_atTop) z lim,?_⟩
  have e : z a = t := tendsto_nhds_unique (tendsto_pi_nhds.mp lim a)
    ((converge hd').comp hu.tendsto_atTop)
  rwa [e,dist_self]

theorem ClosedNear.expand (h : ClosedNear P E) (hy : Law P y) (per : Period k y)
    (hk : 0 < k) {f : ℕ → X} {g : ℕ → G} (hf : ∀ n, f n ∈ E)
    (hg : Tendsto (fun i => P.w (g i)) atTop (𝓝 0))
    (hl : Tendsto (fun i => sh (g i) (f i)) atTop (𝓝 y))
    (hn : ∀ᶠ i in atTop, ∀ r, sh (g i) (f i) - y ≠ wave P r)
    (hz : Law P z) : z ∈ E := by
  apply h.full _ hz
  intro a t ε he
  obtain ⟨b,δ,hd,hb⟩ := P.amplify hk (half_pos he) a
  have sm := Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hl b) δ hd
  have we := Metric.tendsto_nhds.mp hg _ (half_pos he)
  obtain ⟨i,hi,si,wi⟩ := (hn.and (sm.and we)).exists
  rw [Real.dist_eq,sub_zero] at wi
  obtain ⟨u,hu,close⟩ := hb _ (((h.law _ (hf i)).shift _).sub hy) hi
    (by rwa [Pi.sub_apply, ← dist_eq_norm]) (t-y a)
  refine ⟨f i,hf i,k • u + g i,?_,?_⟩
  · rw [map_add]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · rw [← sh_sh,dist_eq_norm]
    change dist (sh (k • u) (sh (g i) (f i) - y) a) _ < _ at close
    rw [sh_sub,per _,Pi.sub_apply,dist_eq_norm, sub_sub_sub_cancel_right] at close
    exact close.trans (half_lt_self he)

#print axioms ClosedNear.expand

end
end Rotor

end ThreeCubesResearch.QC
