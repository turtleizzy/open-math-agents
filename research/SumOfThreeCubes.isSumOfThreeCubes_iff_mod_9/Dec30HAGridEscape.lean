import Dec30HAGridMulti

/-! The product across the prescribed slices divides every integer attached to a common label if each slice's power divides it. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {L : ℕ} {p : Table} {M : ℕ} {w : ℕ → Point} {z : ℤ}

theorem Frame.accumulate (h : Frame M m k p)
    (co : ∀ i ≤ k, ∀ j ≤ k, i ≠ j →
      (span m k L p (w i) (w i)).Coprime (span m k L p (w j) (w j)))
    (dv : ∀ i ≤ k, (span m k L p (w i) (w i):ℤ)^a ∣ z) (nz : z ≠ 0) :
    ((2:ℤ)^L)^((k+1)*a) ≤ (overhead (m*k) p:ℤ)^((k+1)*a)*|z| := by
  let f (i) := span m k L p (w i) (w i)
  have full : (∏ i ∈ range (k+1),(f i:ℤ)^a) ∣ z := by
    apply Finset.prod_dvd_of_coprime
    · intro i u j b d
      have c : (f i).Coprime (f j) := co i (Nat.le_of_lt_succ (mem_range.mp u)) j (Nat.le_of_lt_succ (mem_range.mp b)) d
      exact (show IsCoprime (f i:ℤ) (f j:ℤ) by simpa [Int.isCoprime_iff_nat_coprime] using c).pow
    exact fun i u => dv i (Nat.le_of_lt_succ (mem_range.mp u))
  have l : ∏ _i ∈ range (k+1),((2:ℤ)^L)^a ≤
      ∏ i ∈ range (k+1),((overhead (m*k) p:ℤ)^a*(f i:ℤ)^a) := by
    apply Finset.prod_le_prod (by intro i _;positivity)
    intro i _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast h.lower L (identical (w i) m)) _
  rw [prod_const,card_range,prod_mul_distrib,prod_const,card_range,←pow_mul,←pow_mul (overhead (m*k) p:ℤ),
    mul_comm a] at l
  exact l.trans (mul_le_mul_of_nonneg_left
    (Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr full)) (by positivity))

theorem Frame.escape {α : Type} [Nonempty α] (h : Frame M m k p) (L a : ℕ)
    (P : ℕ → ℕ → α → Prop)
    (edge : ∀ x y, Near m x y → ∀ i < m, ∀ X Y, P i (span m k L p x x) X →
      P i (span m k L p y y) Y → X = Y)
    (small : ∀ i < m, ∀ g X, P i g X → ∃ z : ℤ, z ≠ 0 ∧
      (overhead (m*k) p:ℤ)^((k+1)*a)*|z| < ((2:ℤ)^L)^((k+1)*a) ∧
      ∀ b, P i b X → (b:ℤ)^a ∣ z) :
    ∃ x, Cell (k*L+1) m x ∧ ∀ i < m, ∀ X, ¬P i (span m k L p x x) X := by
  by_contra! bad
  choose! c r v u using bad
  have l (x y) (hx : Cell (k*L+1) m x) (hy : Cell (k*L+1) m y) (e : c x = c y)
      (s : Near m x y) : v x = v y :=
    edge x y s (c x) (r x hx) _ _ (u x hx) (by rw [e];exact u y hy)
  obtain ⟨i,t,V,w,d,b⟩ := h.collect L c v r l
  have j (s) (e : s ≤ k) : P i (span m k L p (w s) (w s)) V := by
    obtain ⟨a,k,f⟩ := d s e
    simpa only [k,f] using u (w s) a
  obtain ⟨z,nz,lo,hit⟩ := small i t _ _ (j 0 (Nat.zero_le k))
  exact lo.not_ge (h.accumulate b (fun s e => hit _ (j s e)) nz)

#print axioms Frame.accumulate
#print axioms Frame.escape

end
end ThreeCubesResearch.HA.Grid
