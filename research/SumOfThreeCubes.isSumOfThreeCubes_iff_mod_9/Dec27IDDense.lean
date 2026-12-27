import Dec27IDEscape

/-! Two-prime inverse orbits are dense when their rationally rescaled
deviations grow without bound. This proof only uses the topological
difference-set argument, with no assertion on limiting measures. -/

namespace ThreeCubesResearch.ID
open Set

variable {p q k : ℕ} {F : ℕ → ℕ → Set ℝ} {E : Set ℝ} {a c : ℝ}

private theorem shifted {s : ℝ} (h : CircleSet p q E) (hs : Stable s E)
    (hf : Fix s a) (c : ℝ) : Stable s {z | a+c*z∈E} := by
  intro z hz
  obtain ⟨u,hu⟩ := hf
  have he := h.period _ (hs (a+c*z) hz) (-u)
  change a+c*(s*z) ∈ E
  rwa [show a+c*(s*z)=s*(a+c*z)+↑(-u) by push_cast;linear_combination -hu]

theorem Anchor.ray (ha : Anchor p q E k a) (h : CircleSet p q E) (hb : Bases p q)
    (hnear : ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, a+c*z∈E ∧ 0<z ∧ z<δ)
    {y : ℝ} (hy : 0<y) : a+c*y∈E := by
  let G := {z : ℝ | a+c*z∈E}
  have hc : IsClosed G := h.closed.preimage
    (show Continuous (fun z : ℝ => a+c*z) by fun_prop)
  have hp : Stable (↑(p^k):ℝ) G := by
    rw [Nat.cast_pow]
    exact shifted h (h.fst.pow k) ha.left c
  have hq : Stable (↑(q^k):ℝ) G := by
    rw [Nat.cast_pow]
    exact shifted h (h.snd.pow k) ha.right c
  have ht := (hb.pow ha.pos).fill hp hq hnear hy
  rw [hc.closure_eq] at ht
  exact ht

theorem Tower.dense_core (h : Tower p q F) (hb : Bases p q) : core F=univ := by
  obtain ⟨k,a,ha⟩ := h.circle.anchor hb h.core_nonempty
  apply eq_univ_of_forall
  intro y
  by_cases hplus : ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, a+1*z∈core F ∧ 0<z ∧ z<δ
  · obtain ⟨N,hN⟩ := exists_nat_gt (a-y)
    have he := ha.ray h.circle hb hplus (show 0<y+N-a by linarith)
    have := h.circle.period _ he (-(N:ℤ))
    rwa [show y=a+1*(y+N-a)+↑(-(N:ℤ)) by push_cast;ring]
  push Not at hplus
  obtain ⟨D,hD,hno⟩ := hplus
  have hminus : ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, a+(-1)*z∈core F ∧ 0<z ∧ z<δ := by
    intro δ hd
    obtain ⟨x,hx,hne,hh⟩ := ha.accumulate h hb _ (lt_min hD hd)
    have hlt : x<a := by
      have hn := sub_ne_zero.mp (abs_pos.mp hne)
      rcases lt_or_gt_of_ne hn with hl|hl
      · exact hl
      have hf := hno (x-a) (by rwa [show a+1*(x-a)=x by ring]) (sub_pos.mpr hl)
      exact False.elim (not_le.mpr ((abs_lt.mp (lt_min_iff.mp hh).1).2) hf)
    refine ⟨a-x,?_,sub_pos.mpr hlt,?_⟩
    · rwa [show a+(-1)*(a-x)=x by ring]
    exact (abs_sub_lt_iff.mp (lt_min_iff.mp hh).2).2
  obtain ⟨N,hN⟩ := exists_nat_gt (y-a)
  have he := ha.ray h.circle hb hminus (show 0<a+N-y by linarith)
  have := h.circle.period _ he (N:ℤ)
  rwa [show y=a+(-1)*(a+N-y)+↑(N:ℤ) by push_cast;ring]

theorem Tower.hits (h : Tower p q F) (hb : Bases p q) {u v : ℝ} (hgap : u<v) (N : ℕ) :
    ∃ i j : ℕ, N≤ i ∧ N≤ j ∧ ∃ x ∈ F i j, u<x ∧ x<v := by
  have hmid : (u+v)/2 ∈ core F := by rw [h.dense_core hb];trivial
  obtain ⟨x,⟨i,j,hi,hj,hx⟩,hnear⟩ := Metric.mem_closure_iff.mp
    (mem_iInter.mp hmid N) ((v-u)/2) (by linarith)
  rw [Real.dist_eq,abs_sub_lt_iff] at hnear
  exact ⟨i,j,hi,hj,x,hx,by linarith,by linarith⟩

#print axioms Tower.hits
end ThreeCubesResearch.ID
