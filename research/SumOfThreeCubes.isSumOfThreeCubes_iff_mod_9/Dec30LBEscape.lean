import Dec30LBLabel

/-! An arbitrary primitive congruence line admits short vectors outside each plane. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {D L : ℤ}

theorem min_size (h : ∀ v, along P q v → v ≠ 0 → (q:ℤ)^2 ≤ (D * sz v)^3) (hd : 0 < D)
    (hl : L^3 ≤ 8*(q:ℤ)) (lp : 1 ≤ L)
    {v : Vec} (m : along P q v) (n : v ≠ 0) : L^2 ≤ 4*D*sz v := by
  have p := sz_pos n
  apply (pow_le_pow_iff_left₀ (sq_nonneg L) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  have sq := pow_le_pow_left₀ (by positivity) hl 2
  linarith [h v m n]

theorem avoid [NeZero q] (f₀ : dot U (P q) ≡ 1 [ZMOD (q:ℤ)]) (h : ∀ v, along P q v → v ≠ 0 → (q:ℤ)^2 ≤ (D * sz v)^3) (hd : 0 < D)
    (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) (hi : L^3 ≤ 8*(q:ℤ))
    (n : Vec) (hn : n ≠ 0) :
    ∃ v, along P q v ∧ sz v ≤ G D * L^2 ∧ dot n v ≠ 0 := by
  let H := G D*L^2
  let M := 8*D*G D
  have hp : 0 < H := by unfold H G;positivity
  have mp : 0 < M := by unfold M G;positivity
  obtain ⟨i,big⟩ := max_coord n
  have in_box (x : Grid H) (j : Fin 3) : 0 ≤ point x j ∧ point x j ≤ H := by
    have t := (x j).isLt
    unfold point
    omega
  let f : Grid H → Fin 3 → Fin (M+1).toNat := fun x j =>
    ⟨(bin D L (point x j)).toNat,by
      have t : bin D L (point x j) ≤ M :=
        (bin_bounds hd lp (in_box x j).1 (in_box x j).2).2
      omega⟩
  let g : Grid H × Fin q → (Fin 3 → ZMod q) × Fin (M+1).toNat × Fin (M+1).toNat :=
    fun x => (label P q (point x.1) x.2,f x.1 (i+1),f x.1 (i+2))
  have coll : ¬Function.Injective g := by
    intro inj
    have t := Int.ofNat_le.mpr (Fintype.card_le_of_injective g inj)
    simp only [Grid,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0 ≤ M+1),
      Int.toNat_of_nonneg (by omega : 0 ≤ H+1)] at t
    have small : (q:ℤ)^2*(M+1)^2 < (H+1)^3 := bin_card hd lp lo
    have pq : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    linarith [mul_lt_mul_of_pos_right small pq]
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨⟨x,a⟩,⟨y,b⟩,eq,ne⟩ := coll
  simp only [g,Prod.mk.injEq] at eq
  have v : point x - point y ≠ 0 := by
    intro h0
    have p := sub_eq_zero.mp h0
    have e : x = y := by
      ext j
      exact_mod_cast (show ((x j).val:ℤ)=((y j).val:ℤ) from congrFun p j)
    subst y
    exact ne (Prod.ext rfl (label_inj eq.1 f₀))
  have m : along P q (point x-point y) := near.of_congr (label_line eq.1)
  have small (j : Fin 3) (t : f x j=f y j) : 8*D*|(point x-point y) j| < L^2 := by
    have p := congrArg Fin.val t
    change (bin D L (point x j)).toNat=(bin D L (point y j)).toNat at p
    have qx := (bin_bounds hd lp (in_box x j).1 (in_box x j).2).1
    have qy := (bin_bounds hd lp (in_box y j).1 (in_box y j).2).1
    exact bin_eq hd lp (show bin D L (point x j)=bin D L (point y j) by omega)
  refine ⟨_,m,bound ?_,fun e => (min_size h hd hi lp m v).not_gt
    (proj_small hn hd big e (small _ eq.2.1) (small _ eq.2.2))⟩
  intro j
  change |point x j-point y j| ≤ H
  have a1 := in_box x j
  have a2 := in_box y j
  exact abs_le.mpr (by omega)

#print axioms avoid

end
end ThreeCubesResearch.LB
