import Dec30IXHallSeed

/-! Simultaneous congruences and the size of the second parameter. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1000000

variable {n b w t m : ℤ} {k : ℕ}

theorem coprime3 (hw : w ≡ 1 [ZMOD 6]) : IsCoprime w 3 :=
  (transport (hw.of_dvd (by decide : (3:ℤ) ∣ 6)) isCoprime_one_right).symm

theorem coprime4 (hw : w ≡ 1 [ZMOD 6]) : IsCoprime w 4 := by
  have h := (transport (hw.of_dvd (by decide : (2:ℤ) ∣ 6)) isCoprime_one_right).symm
  rw [show (4:ℤ) = 2*2 by decide]
  exact h.mul_right h

structure Input (n b w t : ℤ) (k : ℕ) : Prop where
  b1 : b ≡ 1 [ZMOD 6]
  w1 : w ≡ 1 [ZMOD 6]
  t1 : t ≡ -1 [ZMOD 3*3^k]
  diff : w ∣ P t
  shift : 4*n ≡ b^6*f t [ZMOD w^2]
  padic : 3*3^k ∣ w^6 - 13*b^6 - 4*n

theorem window (hw : w ≡ 1 [ZMOD 6]) (hp : 0 < w) (r : ℤ)
    (hm : m = 3*3^k) :
    ∃ t : ℤ, m*w^2 ≤ t ∧ t ≤ 2*m*w^2 ∧ t ≡ r [ZMOD w^2] ∧ t ≡ -1 [ZMOD m] := by
  have h : IsCoprime (w^2) m := by
    rw [hm]
    exact ((coprime3 hw).mul_right (coprime3 hw).pow_right).pow_left
  obtain ⟨a,ha⟩ := solve h.symm (-1-r)
  let t₀ := r+w^2*a
  have h₁ : t₀ ≡ r [ZMOD w^2] := Int.modEq_iff_dvd.mpr ⟨-a,by unfold t₀; ring⟩
  have h₂ : t₀ ≡ -1 [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    rwa [show -1-t₀ = -1-r-w^2*a by unfold t₀;ring]
  let q := m*w^2
  have pq : 0 < q := by unfold q;rw [hm];positivity
  let t := t₀ % q + q
  have ht : t ≡ t₀ [ZMOD q] := by unfold t Int.ModEq; simp
  have a0 := Int.emod_nonneg t₀ pq.ne'
  have b0 := Int.emod_lt_of_pos t₀ pq
  refine ⟨t,?_,?_,(ht.of_dvd (dvd_mul_left _ _)).trans h₁,
    (ht.of_dvd (dvd_mul_right _ _)).trans h₂⟩
  · change q ≤ _; unfold t; omega
  · rw [show 2*m*w^2 = 2*q by unfold q;ring]
    unfold t; omega

theorem inputs {A L : ℤ} (s : Seed n A L) (h : State n A L b w)
    (hp : 0 < w) (hf : 3*3^k ∣ w^6 - 13*b^6 - 4*n) :
    ∃ t : ℤ, (3*3^k)*w^2 ≤ t ∧ t ≤ 2*(3*3^k)*w^2 ∧ Input n b w t k := by
  have h6 : w ≡ 1 [ZMOD 6] := by
    obtain ⟨x,hx⟩ := s.Leven
    exact h.mod.of_dvd ⟨x,by rw [hx];ring⟩
  have hb := s.avoid w h.mod
  have hw : w ∣ R (4*n) (b^6) := by rw [h.norm]; exact dvd_mul_left _ _
  obtain ⟨r,hr,he⟩ := norm_lift hw hb.of_mul_right_left hb.of_mul_right_right
  obtain ⟨t,lo,hi,ht,h1⟩ := window h6 hp r (rfl : (3:ℤ)*3^k = 3*3^k)
  have ht' := ht.of_dvd (dvd_pow_self w (by decide : 2 ≠ 0))
  exact ⟨t,lo,hi,h.coeff,h6,h1,(modP ht').dvd_iff.mpr hr,
    he.trans ((modf ht.symm).mul_left _),hf⟩

#print axioms inputs

end ThreeCubesResearch.IX.Hall
