import Dec30HAPart

/-! An infinite sequence of individually coherent quadratic lifts with pairwise coprime denominators. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

structure Anchor (n : ℤ) where
  D : ℤ
  A : Vec
  C : ℤ
  points : ℕ → Vec
  good : Good n D A
  family : Family n D A C points

def DisjointPoles (f : ℕ → Anchor n) :=
  Pairwise fun i j => (f i).D.natAbs.Coprime (f j).D.natAbs

theorem Anchor.row (x : Anchor n) : Row n x.points :=
  ⟨x.family.compatible,x.family.accurate⟩

theorem series (nz : n ≠ 0) (ok : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (M : ℕ)
    (pos : 0 < M) :
    ∃ f : ℕ → Anchor n, DisjointPoles f ∧ ∀ j, (f j).D.natAbs.Coprime M := by
  have h (s : ℕ) : ∃ x : Anchor n, x.D.natAbs.Coprime (max 1 s) := by
    obtain ⟨D,A,C,T,g,e,k⟩ := QuadLift.universal nz ok (max 1 s) (show 1 ≤ max 1 s from le_max_left ..)
    exact ⟨⟨D,A,C,T,g,k⟩,by simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp e⟩
  choose y t using h
  let L := Nat.rec (motive:=fun _ => ℕ) M (fun _ s => s*(y s).D.natAbs)
  let f (j : ℕ) := y (L j)
  have e (j) : L (j+1) = L j*(f j).D.natAbs := rfl
  have carry {i j} (l : i ≤ j) : L i ∣ L j := by
    induction j,l using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => rw [e];exact ih.trans (dvd_mul_right ..)
  have a (j) : M ∣ L j := carry (Nat.zero_le j)
  have p (j) : 0 < L j := by
    induction j with
    | zero => exact pos
    | succ j ih =>
      rw [e]
      exact Nat.mul_pos ih ((show 0 < 1 by decide).trans (f j).good.big)
  have c (j) : (f j).D.natAbs.Coprime (L j) := by
    simpa only [max_eq_right (show 1 ≤ L j from p j)] using t (L j)
  have b {i j} (l : i < j) : (f j).D.natAbs.Coprime (f i).D.natAbs := by
    apply Nat.Coprime.of_dvd_right _ (c j)
    apply dvd_trans _ (carry (show i+1 ≤ j from l))
    rw [e];exact dvd_mul_left ..
  refine ⟨f,?_,fun j => Nat.Coprime.of_dvd_right (a j) (c j)⟩
  intro i j l
  rcases lt_or_gt_of_ne l with d|d
  · exact (b d).symm
  exact b d

variable {f : ℕ → Anchor n}
theorem DisjointPoles.dvd (h : DisjointPoles f) (S : Finset ℕ) (p : 0 < q) :
    (∏ i ∈ S, part (f i).D q) ∣ q := by
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have e : (part (f i).D q).Coprime (∏ j ∈ S, part (f j).D q) := by
      apply Nat.Coprime.prod_right
      exact fun j uj => part_coprime p (h (fun c => hi (c.symm ▸ uj)))
    exact e.mul_dvd_of_dvd_of_dvd (part_dvd _ p) ih

#print axioms series
#print axioms DisjointPoles.dvd

end
end ThreeCubesResearch.HA
