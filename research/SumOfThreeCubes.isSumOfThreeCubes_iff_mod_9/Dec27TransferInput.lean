import Dec27TransferLocal

/-! Specialization with a fixed divisor and all needed small-prime conditions. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b d : ℤ}

theorem Good.plan (h : Good b P d) (r : Range b P M) :
    CRSplit.Full.Plan b d.natAbs := by
  refine ⟨r.ne,Int.natAbs_pos.mpr h.pos.ne',?_,?_⟩
  · intro p hp pd
    exact (h.prime p hp (Int.natCast_dvd.mpr pd)).2
  apply Nat.coprime_of_dvd
  intro p hp pd dvd
  obtain ⟨gt,_,hb,_⟩ := h.prime p hp (Int.natCast_dvd.mpr pd)
  rcases hp.dvd_mul.mp dvd with dv|dv
  · have le := r.seven
    rw [show (42:ℕ)=6*7 by decide] at dv
    rcases hp.dvd_mul.mp dv with e|e <;> have := Nat.le_of_dvd (by decide) e <;> omega
  exact hb (Int.natCast_dvd.mpr dv)

theorem inputs (r : Range b P M) (h : Level b) (hd : Good b P d) (L : ℤ) :
    ∃ Y : ℤ, L<Y ∧ Input b Y P ∧ d∣Y^3-b := by
  obtain ⟨Y,hy,h3,_,_,_,hb,h7,h9,he,hp⟩ :=
    CRSplit.Full.prescribed (hd.plan r) P (max L |b|)
  have hL := lt_of_le_of_lt (le_max_left _ _) hy
  have hY := lt_of_le_of_lt (le_max_right _ _) hy
  have y0 := lt_of_le_of_lt (abs_nonneg _) hY
  have y3 : Y≤Y^3 := by
    nlinarith [mul_nonneg (show 0≤Y^2-1 by nlinarith) (show 0≤Y by omega)]
  rw [Int.natAbs_of_nonneg hd.pos.le] at he
  refine ⟨Y,hL,⟨h,⟨by linarith [le_abs_self b],?_⟩,h3,hb,h7,h9⟩,he⟩
  intro p pn pd
  obtain ⟨sp,gt⟩ := hp p pn pd
  have gt' : P<p := gt.elim id (fun e => (hd.prime p pn (Int.natCast_dvd.mpr e)).1)
  exact ⟨gt',sp,r.large gt',Y,pd⟩

#print axioms inputs

end ThreeCubesResearch.ResidualTransfer
