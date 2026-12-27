import Dec27IDAnchor

/-! The expansion of a deviation from a rational point can be
controlled while the two remaining exponents stay arbitrarily large. -/

namespace ThreeCubesResearch.ID
open Set

variable {p q k : ℕ} {F : ℕ → ℕ → Set ℝ} {a : ℝ}

private theorem escape (h : Tower p q F) (hb : Bases p q)
    (ha : Anchor p q (core F) k a) (N : ℕ) {η D : ℝ}
    (hp : (p:ℝ)^k*η ≤ D) (hq : (q:ℝ)^k*η ≤ D)
    {i j : ℕ} {x : ℝ} (hi : N ≤ i) (hj : N ≤ j) (hx : x ∈ F i j)
    (hs : |x-a| ≤ D)
    (hl : (p:ℝ)^(N+k)*q^(N+k)*D < (p:ℝ)^i*q^j*|x-a|) :
    ∃ y ∈ tail F N, η ≤ |y-a| ∧ |y-a| ≤ D := by
  have hp' : 1≤(p:ℝ) := by exact_mod_cast hb.pgt.le
  have hq' : 1≤(q:ℝ) := by exact_mod_cast hb.qgt.le
  generalize hw : i+j=w
  induction w using Nat.strong_induction_on generalizing i j x with
  | h w ih =>
    by_cases ht : η ≤ |x-a|
    · exact ⟨x,⟨i,j,hi,hj,hx⟩,ht,hs⟩
    by_cases h1 : N+k ≤ i
    · let u := i-k
      have hu : u+k=i := Nat.sub_add_cancel (by omega)
      obtain ⟨z,hz⟩ := ha.left
      let y := (p:ℝ)^k*x-z
      have hy : y ∈ F u j := by
        have hf := h.left_pow u j k x (by rwa [hu])
        simpa [y,sub_eq_add_neg] using h.period _ _ _ hf (-z)
      have he : |y-a| = (p:ℝ)^k*|x-a| := by
        rw [show y-a=(p:ℝ)^k*(x-a) by unfold y;rw [mul_sub,hz];ring,
          abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤p^k)]
      apply ih (u+j) (by have := ha.pos;omega) (i:=u) (j:=j) (x:=y)
        (by omega) hj hy _ _ rfl
      · rw [he]
        exact (mul_le_mul_of_nonneg_left (le_of_not_ge ht) (by positivity)).trans hp
      rw [he,show (p:ℝ)^u*q^j*((p:ℝ)^k*|x-a|)=(p:ℝ)^i*q^j*|x-a| by
        rw [←hu,pow_add];ring]
      exact hl
    by_cases h2 : N+k ≤ j
    · let u := j-k
      have hu : u+k=j := Nat.sub_add_cancel (by omega)
      obtain ⟨z,hz⟩ := ha.right
      let y := (q:ℝ)^k*x-z
      have hy : y ∈ F i u := by
        have hf := h.right_pow i u k x (by rwa [hu])
        simpa [y,sub_eq_add_neg] using h.period _ _ _ hf (-z)
      have he : |y-a| = (q:ℝ)^k*|x-a| := by
        rw [show y-a=(q:ℝ)^k*(x-a) by unfold y;rw [mul_sub,hz];ring,
          abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤q^k)]
      apply ih (i+u) (by have := ha.pos;omega) (i:=i) (j:=u) (x:=y)
        hi (by omega) hy _ _ rfl
      · rw [he]
        exact (mul_le_mul_of_nonneg_left (le_of_not_ge ht) (by positivity)).trans hq
      rw [he,show (p:ℝ)^i*q^u*((q:ℝ)^k*|x-a|)=(p:ℝ)^i*q^j*|x-a| by
        rw [←hu,pow_add];ring]
      exact hl
    exfalso
    apply (not_le.mpr hl)
    have hp0 := pow_le_pow_right₀ hp' (show i ≤ N+k by omega)
    have hq0 := pow_le_pow_right₀ hq' (show j ≤ N+k by omega)
    exact mul_le_mul (mul_le_mul hp0 hq0 (by positivity) (by positivity)) hs
      (abs_nonneg _) (by positivity)

theorem Anchor.accumulate (ha : Anchor p q (core F) k a)
    (h : Tower p q F) (hb : Bases p q) (δ : ℝ) (hd : 0<δ) :
    ∃ x ∈ core F, 0 < |x-a| ∧ |x-a| < δ := by
  let D := δ/2
  let L := (p:ℝ)^k+q^k+1
  let η := D/L
  have hD : 0 < D := by unfold D;positivity
  have hL : 0 < L := by unfold L;positivity
  have hη : 0 < η := by unfold η;positivity
  have he : L*η=D := mul_div_cancel₀ _ hL.ne'
  have hp : (p:ℝ)^k*η ≤ D :=
    (mul_le_mul_of_nonneg_right (show (p:ℝ)^k≤L by unfold L;linarith [(show 0≤(q:ℝ)^k by positivity)]) hη.le).trans_eq he
  have hq : (q:ℝ)^k*η ≤ D := by
    have : (q:ℝ)^k≤L := by unfold L;linarith [(show 0≤(p:ℝ)^k by positivity)]
    exact (mul_le_mul_of_nonneg_right this hη.le).trans_eq he
  let A := Icc (a-D) (a+D) ∩ {x : ℝ | η ≤ |x-a|}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le
    continuous_const (by fun_prop))
  have hw (N : ℕ) : ∃ x ∈ A, x ∈ tail F N := by
    obtain ⟨M,hM⟩ := h.apart a ha.torsion ((p:ℝ)^(N+k)*q^(N+k)*D)
    obtain ⟨x,⟨i,j,hi,hj,hx⟩,hnear⟩ :=
      Metric.mem_closure_iff.mp (mem_iInter.mp ha.mem (N+M)) D hD
    rw [Real.dist_eq,abs_sub_comm] at hnear
    obtain ⟨y,hy,h1,h2⟩ := escape h hb ha N hp hq (by omega : N ≤ i) (by omega : N ≤ j)
      hx hnear.le (hM i j (by omega) (by omega) x hx)
    obtain ⟨hb1,hb2⟩ := abs_le.mp h2
    exact ⟨y,⟨⟨by linarith,by linarith⟩,h1⟩,hy⟩
  obtain ⟨x,hx,⟨hl,hu⟩,hlo⟩ := core_witness hA hw
  exact ⟨x,hx,hη.trans_le hlo,abs_lt.mpr ⟨by unfold D at hl;linarith,
    by unfold D at hu;linarith⟩⟩

#print axioms Anchor.accumulate
end ThreeCubesResearch.ID
