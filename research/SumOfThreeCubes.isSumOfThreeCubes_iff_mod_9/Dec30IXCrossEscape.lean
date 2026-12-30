import Dec30IXCrossGap

/-! Escaping all cube classes with bounded integer representatives by taking a finite set of Pell moves. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 900000

private theorem product_cover {r q N L : ℤ} (e : Frame r q) (t : 2*N < r^2)
    (h : ∀ v : ℤ, Good v → ∃ d a : ℤ, 0 < d ∧ d ≤ L ∧ 0 < a ∧ v=d*a^3)
    (u : Move) (hu : u.limit ≤ N) :
    ∃ d : Fin (L.toNat + 1) × Fin (L.toNat + 1), ∃ a : ℤ,
      0 < (d.1.val:ℤ)*d.2.val ∧ 0 < a ∧ u.product r = (d.1.val:ℤ)*d.2.val*a^3 := by
  have ht : 13678328*u.a^2 < r^2 := by
    have hp := (u.bounds hu).1
    have hm := (u.bounds hu).2.1
    omega
  obtain ⟨p,s⟩ := neighbors u e ht
  obtain ⟨d,a,hd,ld,ha,pa⟩ := h _ p
  obtain ⟨f,b,hf,lf,hb,pb⟩ := h _ s
  refine ⟨(⟨d.toNat,by omega⟩, ⟨f.toNat, by omega⟩), a*b, ?_, by positivity, ?_⟩
  · change 0 < (d.toNat:ℤ)*f.toNat
    rw [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hf.le]
    positivity
  · change u.product r = (d.toNat:ℤ)*f.toNat*(a*b)^3
    rw [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hf.le, ← product_identity u e, pa,pb]
    ring

/-- The positive indices are not covered by any finite set of integer multiples of cubes. -/
theorem escape (L : ℤ) :
    ∃ v : ℤ, Good v ∧ ∀ d a : ℤ, 0 < d → d ≤ L → 0 < a → v ≠ d*a^3 := by
  classical
  by_contra! h
  let I := Fin ((L.toNat+1)^2+1)
  let U : I → Move := fun i => Infinite.natEmbedding Move i.val
  obtain ⟨D,hD⟩ := (Set.finite_range (fun i : I => (U i).limit)).bddAbove
  let N := max 10000 D
  have hN : 10000 ≤ N := le_max_left _ _
  have limits : ∀ i, (U i).limit ≤ N := fun i =>
    le_trans (hD (Set.mem_range_self i)) (le_max_right _ _)
  obtain ⟨r,q,ht,e⟩ := frames (N^3+2*N)
  have hn : 0 < N := by omega
  have hr : N^3 < r := by omega
  have hp : 0 < N^3 := by positivity
  have t : 2*N < r^2 := by nlinarith
  choose d a hd ha eq using fun i : I => product_cover e t h (U i) (limits i)
  obtain ⟨i,j,hij,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt d (by
    simp [I,pow_two])
  have g := no_repeated_multiplier (U i) (U j) (limits i) (limits j) hr t
    ((d i).1.val*(d i).2.val) (a i) (a j) (hd i) (ha i) (ha j) (eq i)
    (by rw [hc]; exact eq j)
  exact hij (Fin.ext ((Infinite.natEmbedding Move).injective g))

#print axioms escape

end ThreeCubesResearch.IX.Cross
