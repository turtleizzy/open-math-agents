import Dec27CRFiber

/-! The one-dimensional expansion is only used at a fixed second
index. Its spacing constant is allowed to depend on that index. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID Set

def FiberApart (p : ℕ) (F : ℕ → ℕ → Set ℝ) : Prop :=
  ∀ a : ℝ, Torsion a → ∀ j : ℕ, ∀ C : ℝ, ∃ N : ℕ,
    ∀ i ≥ N, ∀ x ∈ F i j, C < (p:ℝ)^i*|x-a|

variable {p q k : ℕ} {F : ℕ → ℕ → Set ℝ} {a : ℝ}

private theorem escape (h : Tower p q F) (hb : Bases p q)
    (ha : Anchor p q (envelope F) k a) (N : ℕ) {η D : ℝ}
    (hp : (p:ℝ)^k*η ≤ D) {i j : ℕ} {x : ℝ} (hi : N ≤ i)
    (hx : x ∈ F i j) (hs : |x-a| ≤ D)
    (hl : (p:ℝ)^(N+k)*D < (p:ℝ)^i*|x-a|) :
    ∃ i ≥ N, ∃ y ∈ F i j, η ≤ |y-a| ∧ |y-a| ≤ D := by
  have hp' : 1≤(p:ℝ) := by exact_mod_cast hb.pgt.le
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases ht : η ≤ |x-a|
    · exact ⟨i,hi,x,hx,ht,hs⟩
    have h1 : N+k ≤ i := by
      by_contra! hn
      have hle := pow_le_pow_right₀ hp' hn.le
      exact not_le.mpr hl (mul_le_mul hle hs (abs_nonneg _) (by positivity))
    let u := i-k
    have hu : u+k=i := Nat.sub_add_cancel (by omega)
    obtain ⟨z,hz⟩ := ha.left
    let y := (p:ℝ)^k*x-z
    have hy : y ∈ F u j := by
      have hf := h.left_pow u j k x (by rwa [hu])
      simpa [y,sub_eq_add_neg] using h.period _ _ _ hf (-z)
    have he : |y-a| = (p:ℝ)^k*|x-a| := by
      rw [show y-a=(p:ℝ)^k*(x-a) by unfold y;rw [mul_sub,hz];ring,
        abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤p^k)]
    apply ih u (by have := ha.pos;omega) (x:=y) (by omega) hy
    · rw [he]
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge ht) (by positivity)).trans hp
    rw [he,←mul_assoc,←pow_add,hu]
    exact hl

theorem envelope_accumulate (ha : Anchor p q (envelope F) k a)
    (h : Tower p q F) (hb : Bases p q) (hf : FiberApart p F) (δ : ℝ) (hd : 0<δ) :
    ∃ x ∈ envelope F, 0 < |x-a| ∧ |x-a| < δ := by
  let D := δ/2
  let η := D/(p:ℝ)^k
  have hp0 := zero_lt_one.trans hb.pgt
  have hD : 0 < D := by unfold D;positivity
  have hη : 0 < η := by unfold η;positivity
  have hp : (p:ℝ)^k*η = D := mul_div_cancel₀ _ (by positivity)
  let K := Icc (a-D) (a+D) ∩ {x : ℝ | η ≤ |x-a|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le
    continuous_const (by fun_prop))
  have hw (N : ℕ) : ∃ j ≥ N, ∃ x ∈ fiber F j, x ∈ K := by
    obtain ⟨j,hj,b,hb',hba⟩ := cluster_near ha.mem N (half_pos hD)
    refine ⟨j,hj,cluster_witness hK ?_⟩
    intro M
    obtain ⟨L,hL⟩ := hf a ha.torsion j ((p:ℝ)^(M+k)*D)
    obtain ⟨i,hi,x,hx,hxb⟩ := cluster_near hb' (M+L) (half_pos hD)
    have hxa : |x-a| ≤ D := by linarith [abs_sub_le x b a]
    obtain ⟨u,hu,y,hy,h1,h2⟩ := escape h hb ha M hp.le (by omega : M ≤ i)
      hx hxa (hL i (by omega) x hx)
    obtain ⟨hb1,hb2⟩ := abs_le.mp h2
    exact ⟨u,hu,y,hy,⟨by linarith,by linarith⟩,h1⟩
  obtain ⟨x,hx,⟨hl,hu⟩,hlo⟩ := cluster_witness hK hw
  exact ⟨x,hx,hη.trans_le hlo,abs_lt.mpr ⟨by unfold D at hl;linarith,
    by unfold D at hu;linarith⟩⟩

#print axioms envelope_accumulate
end ThreeCubesResearch.CR
