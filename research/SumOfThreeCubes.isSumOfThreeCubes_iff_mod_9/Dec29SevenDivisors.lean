import Dec29SevenBox

/-! Counting all scales of a short dual vector by divisors of its last coordinate. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

variable {N G t g d Y : ℤ} {x v : Vec}

theorem dual_all (N G t g d : ℤ) (x : Vec) :
    dual N G t g d x=dual N 1 t g d ![x 0,x 1,G*x 2] := by
  ext i
  fin_cases i <;> simp [dual] <;> ring

theorem last_ne (h : v=dual N G t g d x) (small : sz v< N) (nz : v≠0) :
    v 2≠0 := by
  have f (i : Fin 3) (a : N∣v i) : v i=0 := by
    by_contra ne
    have z := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr a)
    exact (z.trans (coord v i)).not_gt small
  obtain ⟨_,e,a⟩ := dual_congr _ _ _ _ _ _ _ h
  intro q
  rw [q,zero_mul,add_zero] at e
  have z := f _ e
  rw [q,z,zero_mul,zero_mul,add_zero,add_zero] at a
  have u := f _ ((dvd_pow_self N (by decide : 2≠0)).trans a)
  apply nz
  ext i
  fin_cases i
  · exact u
  · exact z
  · exact q

theorem divisors (y : Y< N) (C : Finset ℕ) (S : Finset Vec)
    (cover : ∀ x, dual N 1 t g d x≠0 → sz (dual N 1 t g d x)≤ Y → dual N 1 t g d x∈S)
    (short : ∀ G∈C, ∃ x, dual N G t g d x≠0 ∧ sz (dual N G t g d x)≤ Y) :
    C.card ≤ ∑ v∈S, (v 2).natAbs.divisors.card := by
  classical
  choose! x ne bd using short
  let f (G : ℕ) := dual N G t g d (x G)
  have subset : C.image f ⊆ S := by
    intro v hv
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hv
    unfold f
    rw [dual_all]
    apply cover
    · rw [←dual_all];exact ne _ hG
    · rw [←dual_all];exact bd _ hG
  rw [card_eq_sum_card_image f C]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro v _
  apply card_le_card
  intro G hG
  obtain ⟨s,rfl⟩ := mem_filter.mp hG
  have a : f G 2≠0 := last_ne (G:=(G:ℤ)) (t:=t) (g:=g) (d:=d) (x:=x G)
    rfl ((bd _ s).trans_lt y) (ne _ s)
  have m : (G:ℤ)∣f G 2 := (dual_congr N G t g d (x G) _ rfl).1
  exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr m,Int.natAbs_ne_zero.mpr a⟩

#print axioms last_ne
#print axioms divisors

end ThreeCubesResearch.Seven
