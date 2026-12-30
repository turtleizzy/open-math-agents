import Dec30HASeed

/-! Any prescribed number of distinct denominator primes per anchor, with pairwise disjoint supports and simultaneous avoidance. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

theorem rich_anchor (nz : n ≠ 0) (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (m : ℕ) (v : 0 < m) (L : ℕ) (l : 0 < L) :
    ∃ x : Anchor n, x.D.natAbs.Coprime m ∧ Rich x.D L := by
  obtain ⟨Q,s,u,h,r,y⟩ := rich_centers nz ok
    (show m*2*3*n.natAbs ≠ 0 by positivity) L
  have big : 1 < (Q 3).natAbs := by
    obtain ⟨S,w,f⟩ := y
    obtain ⟨p,t⟩ := card_pos.mp (w.symm ▸ l : 0 < S.card)
    exact (f p t).1.one_lt.trans_le (Nat.le_of_dvd (Int.natAbs_pos.mpr u) (f p t).2)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  have d : IsCoprime (Q 3) n :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      simpa only [Int.natAbs_natCast] using (Int.isCoprime_iff_nat_coprime.mp h.of_mul_left_right.symm))
  have t := h.of_mul_left_left
  have z : Good n (Q 3) (fun i => Q i.castSucc) :=
    ⟨big,s,t.of_mul_left_left.of_mul_left_right.symm,t.of_mul_left_right.symm,d,r⟩
  obtain ⟨C,T,g⟩ := z.all
  have c := Int.isCoprime_iff_nat_coprime.mp t.of_mul_left_left.of_mul_left_left.symm
  rw [Int.natAbs_natCast] at c
  exact ⟨⟨Q 3,fun i => Q i.castSucc,C,T,z,g⟩,c,y⟩

theorem rich_series (nz : n ≠ 0) (ok : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (M : ℕ)
    (pos : 0 < M) (L : ℕ → ℕ) (l : ∀ j, 0 < L j) :
    ∃ f : ℕ → Anchor n, DisjointPoles f ∧
       ∀ j, (f j).D.natAbs.Coprime M ∧ Rich (f j).D (L j) := by
  choose y t w using fun j s => rich_anchor nz ok (max 1 s)
    (show 1 ≤ max 1 s from le_max_left ..) (L j) (l j)
  let H := Nat.rec (motive:=fun _ => ℕ) M (fun j s => s*(y j s).D.natAbs)
  let f (j : ℕ) := y j (H j)
  have e (j) : H (j+1) = H j*(f j).D.natAbs := rfl
  have carry {i j} (k : i ≤ j) : H i ∣ H j := by
    induction j,k using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => rw [e];exact ih.trans (dvd_mul_right ..)
  have a (j) : M ∣ H j := carry (Nat.zero_le j)
  have p (j) : 0 < H j := by
    induction j with
    | zero => exact pos
    | succ j ih =>
      rw [e]
      exact Nat.mul_pos ih ((show 0 < 1 by decide).trans (f j).good.big)
  have c (j) : (f j).D.natAbs.Coprime (H j) := by
    simpa only [max_eq_right (show 1 ≤ H j from p j)] using t j (H j)
  have b {i j} (k : i < j) : (f j).D.natAbs.Coprime (f i).D.natAbs := by
    apply Nat.Coprime.of_dvd_right _ (c j)
    apply dvd_trans _ (carry (show i+1 ≤ j from k))
    rw [e];exact dvd_mul_left ..
  refine ⟨f,?_,fun j => ⟨Nat.Coprime.of_dvd_right (a j) (c j),w j (H j)⟩⟩
  intro i j k
  rcases lt_or_gt_of_ne k with d|d
  · exact (b d).symm
  exact b d

#print axioms rich_anchor
#print axioms rich_series

end
end ThreeCubesResearch.HA
