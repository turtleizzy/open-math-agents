import Dec27CRFiberEscape

/-! Use the two expanding directions on the limit after proving
accumulation by expansion in the first direction alone.
The final step follows the ray argument of Dec27IDDense. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID Set

variable {p q : ℕ} {F : ℕ → ℕ → Set ℝ}

theorem envelope_dense (h : Tower p q F) (hb : Bases p q) (hf : FiberApart p F) : envelope F=univ := by
  obtain ⟨k,a,ha⟩ := (envelope_circle h).anchor hb (envelope_nonempty h)
  apply eq_univ_of_forall
  intro y
  by_cases hplus : ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, a+1*z∈envelope F ∧ 0<z ∧ z<δ
  · obtain ⟨N,hN⟩ := exists_nat_gt (a-y)
    have he := ha.ray (envelope_circle h) hb hplus (show 0<y+N-a by linarith)
    have := (envelope_circle h).period _ he (-(N:ℤ))
    rwa [show y=a+1*(y+N-a)+↑(-(N:ℤ)) by push_cast;ring]
  push Not at hplus
  obtain ⟨D,hD,hno⟩ := hplus
  have hminus : ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, a+(-1)*z∈envelope F ∧ 0<z ∧ z<δ := by
    intro δ hd
    obtain ⟨x,hx,hne,hh⟩ := envelope_accumulate ha h hb hf _ (lt_min hD hd)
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
  have he := ha.ray (envelope_circle h) hb hminus (show 0<a+N-y by linarith)
  have := (envelope_circle h).period _ he (N:ℤ)
  rwa [show y=a+(-1)*(a+N-y)+↑(N:ℤ) by push_cast;ring]

theorem fiber_hits (h : Tower p q F) (hb : Bases p q) (hf : FiberApart p F)
    {u v : ℝ} (hgap : u<v) (N : ℕ) :
    ∃ j ≥ N, ∀ M : ℕ, ∃ i ≥ M, ∃ x ∈ F i j, u<x ∧ x<v := by
  have hm : (u+v)/2 ∈ envelope F := by rw [envelope_dense h hb hf];trivial
  have hd : 0 < (v-u)/4 := by linarith
  obtain ⟨j,hj,b,hb',h1⟩ := cluster_near hm N hd
  refine ⟨j,hj,?_⟩
  intro M
  obtain ⟨i,hi,x,hx,h2⟩ := cluster_near hb' M hd
  rw [abs_lt] at h1 h2
  exact ⟨i,hi,x,hx,by linarith,by linarith⟩

#print axioms fiber_hits
end ThreeCubesResearch.CR
