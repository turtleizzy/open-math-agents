import Mathlib.NumberTheory.Chebyshev

/-! An elementary nonlacunarity estimate for the semigroup generated
by two coprime integers larger than one. -/

namespace ThreeCubesResearch.ID
open Set

theorem real_bins {f : ℕ → ℝ} {C δ : ℝ} (hi : Function.Injective f)
    (hf : ∀ i, 0 ≤ f i ∧ f i < C) (hd : 0 < δ) :
    ∃ i j, f j < f i ∧ f i < f j + δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C/δ)
  let g (i : ℕ) := ⌊f i/δ⌋₊
  have hg (i : ℕ) : g i < N := by
    rw [show g i=⌊f i/δ⌋₊ from rfl,Nat.floor_lt (div_nonneg (hf i).1 hd.le)]
    exact (div_lt_div_of_pos_right (hf i).2 hd).trans hN
  let h : Fin (N+1) → Fin N := fun i => ⟨g i.val,hg i.val⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt h (by simp)
  have he' : g i.val=g j.val := congrArg Fin.val he
  have hne' : f i.val≠f j.val := fun ht => hne (Fin.ext (hi ht))
  have near (a b : ℕ) (hab : g a=g b) : f a < f b+δ := by
    have h1 : f a/δ < (g a:ℝ)+1 := Nat.lt_floor_add_one _
    rw [hab] at h1
    have h2 : (g b:ℝ) ≤ f b/δ := Nat.floor_le (div_nonneg (hf b).1 hd.le)
    apply (div_lt_div_iff_of_pos_right hd).mp
    rw [add_div,div_self hd.ne']
    linarith
  exact (lt_or_gt_of_ne hne').elim
    (fun h0 => ⟨j.val,i.val,h0,near _ _ he'.symm⟩)
    (fun h0 => ⟨i.val,j.val,h0,near _ _ he'⟩)

structure Bases (p q : ℕ) : Prop where
  pgt : 1 < p
  qgt : 1 < q
  cop : p.Coprime q

variable {p q : ℕ} {E : Set ℝ}

def Stable (p : ℝ) (E : Set ℝ) : Prop := ∀ x ∈ E, p*x ∈ E

theorem Stable.pow {p : ℝ} (h : Stable p E) (k : ℕ) : Stable (p^k) E := by
  induction k with
  | zero => simp [Stable]
  | succ k ih =>
    intro x hx
    rw [pow_succ,mul_assoc]
    exact ih _ (h x hx)

theorem Stable.mul {p q : ℝ} (h : Stable p E) (h' : Stable q E) : Stable (p*q) E :=
  fun x hx => by rw [mul_assoc];exact h _ (h' x hx)

theorem Bases.pow (h : Bases p q) {k : ℕ} (hk : 0<k) : Bases (p^k) (q^k) :=
  ⟨one_lt_pow₀ h.pgt hk.ne',one_lt_pow₀ h.qgt hk.ne',h.cop.pow _ _⟩

theorem Bases.close (h : Bases p q) (hp : Stable p E) (hq : Stable q E)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ A B : ℝ, Stable A E ∧ Stable B E ∧ 1<B ∧ 1<A/B ∧ A/B<1+δ := by
  have hp0 : 0<p := lt_trans Nat.zero_lt_one h.pgt
  have hq0 : 0<q := lt_trans Nat.zero_lt_one h.qgt
  let k (i : ℕ) := Nat.log q (p^i)
  let f (i : ℕ) := (p:ℝ)^i/(q:ℝ)^k i
  have hf (i : ℕ) : 1 ≤ f i ∧ f i < q := by
    unfold f
    rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),one_mul,mul_comm (q:ℝ)]
    constructor
    · exact_mod_cast Nat.pow_log_le_self q (pow_ne_zero i hp0.ne')
    rw [←pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self h.qgt (p^i)
  have hi : Function.Injective f := by
    intro i j he
    have hh : p^i*q^(k j) = p^j*q^(k i) := by
      unfold f at he
      rw [div_eq_div_iff (by positivity) (by positivity)] at he
      exact_mod_cast he
    have h1 : p^i∣p^j := (h.cop.pow i (k i)).dvd_of_dvd_mul_right
      (by rw [←hh];exact dvd_mul_right _ _)
    have h2 : p^j∣p^i := (h.cop.pow j (k j)).dvd_of_dvd_mul_right
      (by rw [hh];exact dvd_mul_right _ _)
    exact (pow_right_strictMono₀ h.pgt).injective (Nat.dvd_antisymm h1 h2)
  obtain ⟨i,j,hl,hr⟩ := real_bins hi (fun i =>
    ⟨zero_le_one.trans (hf i).1,(hf i).2⟩) hd
  let A := (p:ℝ)^i * (q:ℝ)^k j * (p:ℝ)
  let B := (p:ℝ)^j * (q:ℝ)^k i * (p:ℝ)
  have hfrac : A/B=f i/f j := by
    unfold A B f
    have hpr : 0<(p:ℝ) := by exact_mod_cast hp0
    have hqr : 0<(q:ℝ) := by exact_mod_cast hq0
    field_simp
  have hfp := (zero_lt_one.trans_le (hf j).1)
  have hp1 : 1<(p:ℝ) := by exact_mod_cast h.pgt
  have hq1 : 1<(q:ℝ) := by exact_mod_cast h.qgt
  refine ⟨A,B,((hp.pow i).mul (hq.pow _)).mul hp,((hp.pow j).mul (hq.pow _)).mul hp,?_,?_,?_⟩
  · exact one_lt_mul_of_le_of_lt (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hp1.le) (one_le_pow₀ hq1.le)) hp1
  · rw [hfrac,one_lt_div hfp]
    exact hl
  rw [hfrac,div_lt_iff₀ hfp]
  nlinarith [(hf j).1]

theorem Bases.fill (h : Bases p q) (hp : Stable p E) (hq : Stable q E)
    (hz : ∀ δ : ℝ, 0 < δ → ∃ x ∈ E, 0 < x ∧ x < δ) {y : ℝ}
    (hy : 0<y) : y ∈ closure E := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨A,B,hA,hB,hb,hr,hr'⟩ := h.close hp hq (div_pos he hy)
  have hb0 : 0<B := zero_lt_one.trans hb
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt B hr
  obtain ⟨x,hx,hx0,hx'⟩ := hz (y/B^j) (by positivity)
  have hyx : B^j ≤ y/x := by
    rw [le_div_iff₀ hx0,mul_comm]
    exact ((lt_div_iff₀ (by positivity)).mp hx').le
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans hyx) hb
  have hkj : j≤k := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hb).mp (hyx.trans_lt hk'))
  let Y := y/(B^k*x)
  have hy1 : 1≤Y := by
    rw [show Y=y/(B^k*x) from rfl,one_le_div (by positivity)]
    exact (le_div_iff₀ hx0).mp hk
  have hy2 : Y<B := by
    unfold Y
    rw [div_lt_iff₀ (by positivity),←mul_assoc,←pow_succ']
    exact (div_lt_iff₀ hx0).mp hk'
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hy1 hr
  have hik : i ≤ k := (pow_le_pow_iff_right₀ hr).mp
    (hi.trans ((hy2.trans hj).le.trans (pow_le_pow_right₀ hr.le hkj)))
  let z := (A/B)^i*(B^k*x)
  have hz' : z ∈ E := by
    have h0 := (hA.pow i).mul (hB.pow (k-i)) x hx
    have hze : z = A^i*B^(k-i)*x := by
      unfold z
      rw [div_pow,pow_sub₀ _ hb0.ne' hik]
      ring
    rw [hze]
    exact h0
  have hz1 : z ≤ y := (le_div_iff₀ (show 0<B^k*x by positivity)).mp hi
  have hz2 : y < (A/B)*z := by
    have := (div_lt_iff₀ (show 0<B^k*x by positivity)).mp hi'
    rw [pow_succ',mul_assoc] at this
    exact this
  refine ⟨z,hz',?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz1)]
  have h0 := mul_lt_mul_of_pos_right hr' hy
  rw [add_mul,div_mul_cancel₀ _ hy.ne'] at h0
  linarith only [h0,hz2,mul_le_mul_of_nonneg_left hz1 (sub_nonneg.mpr hr.le)]

#print axioms Bases.fill
end ThreeCubesResearch.ID
