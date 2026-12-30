import Dec29SwitchProject

/-! A nonzero vector at the square-root scale by counting on a square grid. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Finset

theorem square_grid (B : ℕ) (p : 0< B) (A W : Vec) :
    ∃ m j : ℤ, (m≠0 ∨ j≠0) ∧ |m|≤(B:ℤ) ∧ |j|≤(B:ℤ) ∧ Lattice A W (B*B) m j := by
  let v := (B:ℤ)*B
  have w : 0< v := by unfold v;positivity
  let S := Icc (0:ℤ) (B:ℤ)
  let H := Ico (0:ℤ) v
  let f (x : ℤ × ℤ) := x.1*slope A W 2-x.2*slope A W 1
  have size : H.card < (S ×ˢ S).card := by
    unfold H S
    rw [card_product,Int.card_Icc,Int.card_Ico]
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,sub_zero,sub_zero,Int.toNat_of_nonneg w.le,
      Int.toNat_of_nonneg (by positivity)]
    unfold v
    nlinarith
  have mem (x : ℤ × ℤ) : f x % v ∈ H := by
    have t := Int.emod_lt (f x) w.ne'
    rw [Int.natAbs_of_nonneg w.le] at t
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ w.ne',t⟩
  obtain ⟨x,hx,y,hy,ne,s⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun x => f x % v) size (fun t _ => mem t)
  simp only [mem_product,S,mem_Icc] at hx hy
  refine ⟨x.1-y.1,x.2-y.2,?_,abs_le.mpr (by omega),abs_le.mpr (by omega),?_⟩
  · by_contra! e
    exact ne (Prod.ext (sub_eq_zero.mp e.1) (sub_eq_zero.mp e.2))
  · have d : v∣f x-f y := Int.modEq_iff_dvd.mp (show f y ≡ f x [ZMOD v] from s.symm)
    unfold Lattice
    rw [Nat.cast_mul,show (x.1-y.1)*slope A W 2-(x.2-y.2)*slope A W 1=f x-f y by unfold f;ring]
    exact d

#print axioms square_grid

end ThreeCubesResearch.Switch
