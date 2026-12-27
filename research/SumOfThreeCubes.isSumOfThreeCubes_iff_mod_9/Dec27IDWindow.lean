import Dec27IDShifts

/-! For any invertible step w, one of the forward differences gives
a short nonzero translation by a multiple of w. -/

namespace ThreeCubesResearch.ID
variable {n L H b w : ℤ} {J : ℕ → ℤ} {k : ℕ}

private theorem bins (hH : 0 < H) (hk : 0 < k) (A : ℕ → ℤ)
    (ha : ∀ i, 0 ≤ A i ∧ A i < H) :
    ∃ i j : ℕ, j < i ∧ i ≤ k ∧ (k:ℤ)*|A i-A j| < H := by
  let g (i : ℕ) := (k:ℤ)*A i/H
  have hg (i : ℕ) : 0 ≤ g i ∧ g i < k := by
    have hkp : 0 < (k:ℤ) := by exact_mod_cast hk
    exact ⟨Int.ediv_nonneg (mul_nonneg hkp.le (ha i).1) hH.le,
      (Int.ediv_lt_iff_lt_mul hH).mpr (mul_lt_mul_of_pos_left (ha i).2 hkp)⟩
  let f : Fin (k+1) → Fin k := fun i =>
    ⟨(g i.val).toNat,by have := hg i.val;omega⟩
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hxy : g x.val=g y.val := by
    have hx := hg x.val
    have hy := hg y.val
    have he' : (g x.val).toNat=(g y.val).toNat := congrArg Fin.val he
    omega
  have close (i j : ℕ) (hij : g i=g j) : (k:ℤ)*|A i-A j| < H := by
    have h1 (a : ℕ) : g a*H ≤ (k:ℤ)*A a := Int.ediv_mul_le _ hH.ne'
    have h2 (a : ℕ) : (k:ℤ)*A a < g a*H+H := (Int.ediv_le_iff_le_mul hH).mp le_rfl
    have h1i := h1 i
    have h2i := h2 i
    have h1j := h1 j
    have h2j := h2 j
    rw [hij] at h1i h2i
    rcases le_total 0 (A i-A j) with h|h
    · rw [abs_of_nonneg h,mul_sub];omega
    rw [abs_of_nonpos h,neg_sub,mul_sub]
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨y.val,x.val,h,Nat.le_of_lt_succ y.isLt,close _ _ hxy.symm⟩
  exact ⟨x.val,y.val,h,Nat.le_of_lt_succ x.isLt,close _ _ hxy⟩

theorem RootShifts.small_translation (h : RootShifts n L H b J k)
    (hk : 0 < k) (hw : IsCoprime w H) :
    ∃ t : ℤ, t ≠ 0 ∧ (k:ℤ)*|t| < H ∧ (b+w*t)^3 ≡ n [ZMOD H] := by
  obtain ⟨u,v,hu⟩ := hw
  have he : w*u ≡ 1 [ZMOD H] := Int.modEq_iff_dvd.mpr ⟨v,by linarith⟩
  let A (i : ℕ) := (u*J i)%H
  have ha (i : ℕ) : w*A i ≡ J i [ZMOD H] := by
    have hh := (Int.mod_modEq (u*J i) H).mul_left w
    rw [←mul_assoc] at hh
    simpa using hh.trans (he.mul_right (J i))
  obtain ⟨i,j,hj,hi,hb⟩ := bins h.pos hk A (fun _ =>
    ⟨Int.emod_nonneg _ h.pos.ne',Int.emod_lt_of_pos _ h.pos⟩)
  refine ⟨A i-A j,?_,hb,?_⟩
  · intro h0
    have hh : A i=A j := sub_eq_zero.mp h0
    apply h.diff i j hj hi
    exact (ha i).symm.trans (hh.symm ▸ ha j)
  rw [mul_sub,←add_sub_assoc]
  exact ((((Int.ModEq.refl b).add (ha i)).sub (ha j)).pow 3).trans (h.pair i j hj.le hi)

#print axioms RootShifts.small_translation
end ThreeCubesResearch.ID
