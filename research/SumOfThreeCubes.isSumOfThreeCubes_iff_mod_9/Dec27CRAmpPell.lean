import Dec27CRAmp

/-! Positive and negative returns to every prescribed progression
on an indefinite conic of negative norm. -/

namespace ThreeCubesResearch.CubicReturn.Amp

variable {r j u v D M a b : ℤ}

theorem left (hr : r ≠ 0) : A r ≤ -107 := by
  have h : 1 ≤ r^2 := by
    have := sq_pos_of_ne_zero hr
    omega
  have hn := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) h 3
  rw [← pow_mul] at hn
  norm_num at hn
  unfold A
  omega

theorem j_ne (r h : ℤ) : J r h ≠ 0 := by
  unfold J A
  omega

theorem nonsquare (r : ℤ) : ¬ IsSquare (-3*A r) := by
  rintro ⟨x,hx⟩
  have h : (x : ZMod 9)^2 = 6 := by
    have ht := congrArg (Int.castRingHom (ZMod 9)) hx
    unfold A at ht
    simp only [map_mul, map_sub, map_one, map_pow, map_neg, map_ofNat,
      Int.coe_castRingHom] at ht
    rw [show (108 : ZMod 9) = 0 by decide, zero_mul, sub_zero, mul_one] at ht
    rw [pow_two, ← ht]
    decide
  have hn : ∀ x : ZMod 9, x^2 ≠ 6 := by decide
  exact hn _ h

theorem positive (hr : r ≠ 0) : 0 < L r ∧ 0 < -27*r^2*(A r+3) := by
  have h := left hr
  constructor
  · unfold L
    nlinarith [sq_nonneg (A r+5)]
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by decide)
      (sq_pos_of_ne_zero hr)) (by omega)

theorem dominance (hD : 0<D) (ns : ¬ IsSquare D) (hM : 0<M)
    (neg : a^2 < D*b^2) (hb : 0 ≤ b) (H : ℤ) (hH : 0 ≤ H) :
    ∃ p q : ℤ, p^2-D*q^2=1 ∧ M ∣ p-1 ∧ M ∣ q ∧ H+|p*a| < D*q*b := by
  obtain ⟨p,q,hp,hq,hq₀,hpq,hm,hm'⟩ :=
    CubicGapPell.large_solution hD ns hM (H^2+a^2+2*H*(D+1)*|a|)
  refine ⟨p,q,hp,hm,hm',?_⟩
  have hp₀ : 0 < p := by omega
  have hq₁ : 1 ≤ q := by omega
  have hD₁ : 1 ≤ D := by omega
  have hpp : p ≤ (D+1)*q := by
    have h1 := mul_nonneg (show 0 ≤ D^2 + D by positivity) (sq_nonneg q)
    nlinarith [sq_nonneg (q-1)]
  have hsmall : H^2+a^2+2*H*|p*a| < D*q^2 := by
    rw [abs_mul, abs_of_pos hp₀]
    calc
      _ ≤ (H^2+a^2)*q + 2*H*((D+1)*q*|a|) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hq₁
      _ = (H^2+a^2+2*H*(D+1)*|a|)*q := by ring
      _ < q*q := mul_lt_mul_of_pos_right hq hq₀
      _ ≤ D*q^2 := by rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) hD₁
  have hdiff : D*q^2 ≤ (D*q*b)^2 - (p*a)^2 + a^2 := by
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ D*b^2-a^2 by omega)
      (show 0 ≤ D*q^2 by positivity)
    linear_combination hm + a^2*hp
  have hh : (H+|p*a|)^2 < (D*q*b)^2 := by
    rw [add_sq, sq_abs]
    linarith
  have hdb : 0 ≤ D*q*b := by positivity
  by_contra! h
  exact hh.not_ge (pow_le_pow_left₀ hdb h 2)

theorem step {p q k : ℤ} (hr : r ≠ 0) (e : conic r j u v = 0)
    (hk : p=1-A r*k) (h : p^2+3*A r*q^2=1) :
    axis r j (u+k*axis r j u+3*q*v) = p*axis r j u - 3*A r*q*v ∧
    conic r j (u+k*axis r j u+3*q*v) (p*v+q*axis r j u) = 0 := by
  have hy : axis r j (u+k*axis r j u+3*q*v) = p*axis r j u - 3*A r*q*v := by
    rw [hk]
    unfold axis
    ring
  refine ⟨hy,?_⟩
  have h₁ := norm r j u v
  rw [e] at h₁
  have h₂ := norm r j (u+k*axis r j u+3*q*v) (p*v+q*axis r j u)
  rw [hy] at h₂
  have ha : A r ≠ 0 := by have := left hr; omega
  apply mul_left_cancel₀ ha
  linear_combination h₁ - h₂ + ((axis r j u)^2 + 3*A r*v^2)*h

def solution (r j u M w : ℤ) : Prop :=
    w ≡ u [ZMOD M] ∧ ∃ v, conic r j w v = 0

theorem both (hr : r ≠ 0) (hj : j ≠ 0) (hM : 0 < M)
    (e : conic r j u v = 0) (B : ℤ) (hB : 0 ≤ B) :
    (∃ w, B < w ∧ solution r j u M w) ∧
    (∃ w, w < -B ∧ solution r j u M w) := by
  have ha := left hr
  have hd : 0 < -3*A r := by omega
  have hn : (axis r j u)^2 < -3*A r*|v|^2 := by
    have he := norm r j u v
    rw [e] at he
    have hg : 0 < 4*r^2*(27*r^6-1)*j^2 := by
      have h₁ : 0 < 27*r^6-1 := by unfold A at ha; omega
      positivity
    rw [sq_abs]
    linarith
  have ht : 0 < -A r := by omega
  obtain ⟨p,q,hp,⟨k,hk⟩,⟨l,hl⟩,hbig⟩ := dominance hd (nonsquare r) (mul_pos ht hM)
    hn (abs_nonneg _) (-A r*B+|18*r^4*j|) (by positivity)
  have h₀ : p = 1-A r*(M*k) := by linear_combination hk
  have eg : conic r j u |v| = 0 := by unfold conic at *; rw [sq_abs]; exact e
  have pe : p^2+3*A r*q^2=1 := by linear_combination hp
  have ne : p^2+3*A r*(-q)^2=1 := by linear_combination hp
  constructor
  · obtain ⟨hy,ec⟩ := step hr eg h₀ pe
    refine ⟨_, ?_, ?_, _, ec⟩
    · apply (mul_lt_mul_iff_right₀ ht).mp
      have ht' := neg_le_abs (p*axis r j u)
      have hj' := neg_le_abs (18*r^4*j)
      unfold axis at hy ht' hbig ⊢
      linarith
    · symm
      apply Int.modEq_iff_dvd.mpr
      exact ⟨k*axis r j u + 3*(-A r)*l*|v|, by rw [hl]; ring⟩
  · obtain ⟨hy,ec⟩ := step hr eg h₀ ne
    refine ⟨_, ?_, ?_, _, ec⟩
    · apply (mul_lt_mul_iff_right₀ ht).mp
      have ht' := le_abs_self (p*axis r j u)
      have hj' := le_abs_self (18*r^4*j)
      unfold axis at hy ht' hbig ⊢
      linarith
    · symm
      apply Int.modEq_iff_dvd.mpr
      exact ⟨k*axis r j u - 3*(-A r)*l*|v|, by rw [hl]; ring⟩

#print axioms dominance
#print axioms step
#print axioms both

end ThreeCubesResearch.CubicReturn.Amp
