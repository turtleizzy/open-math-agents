import Dec29RootBarrierDirichlet

/-! Two short coordinates from the same integer multiplier. -/
namespace ThreeCubesResearch.RootBarrier

open Finset

variable {B U L : ℤ}

theorem grid (p : 0< U) (q : 0< L) (e : B=U*L) (a b : ℤ) :
    ∃ t m j : ℤ, t≠0 ∧ |t|≤ U^2 ∧ |m|≤ L ∧ |j|≤ L ∧
      B∣m-t*a ∧ B∣j-t*b := by
  have w : 0< B := by rw [e]; positivity
  let S := Icc (0:ℤ) (U^2)
  let A := Ico (0:ℤ) U
  let tag (x c : ℤ) := (x*c%B)/L
  let f (x : ℤ) := (tag x a,tag x b)
  have mem (x c : ℤ) : tag x c∈A := by
    have k := Int.emod_lt (x*c) w.ne'
    rw [Int.natAbs_of_nonneg w.le] at k
    exact mem_Ico.mpr ⟨Int.ediv_nonneg (Int.emod_nonneg _ w.ne') q.le,
      (Int.ediv_lt_iff_lt_mul q).mpr (k.trans_eq e)⟩
  have size : (A ×ˢ A).card < S.card := by
    unfold A S
    rw [card_product,Int.card_Icc,Int.card_Ico]
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,sub_zero,sub_zero,Int.toNat_of_nonneg p.le,
      Int.toNat_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨x,hx,y,hy,ne,s⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=f) size (fun t _ => mem_product.mpr ⟨mem t a,mem t b⟩)
  have diff (c : ℤ) (eq : tag x c=tag y c) :
      |x*c%B-y*c%B|≤ L ∧ B∣(x*c%B-y*c%B)-(x-y)*c := by
    have x1 : tag x c*L≤ x*c%B := Int.ediv_mul_le _ q.ne'
    have x2 : x*c%B<(tag x c+1)*L := Int.lt_ediv_add_one_mul_self _ q
    have y1 : tag y c*L≤ y*c%B := Int.ediv_mul_le _ q.ne'
    have y2 : y*c%B<(tag y c+1)*L := Int.lt_ediv_add_one_mul_self _ q
    rw [eq] at x1 x2
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,⟨y*c/B-x*c/B,?_⟩⟩
    linear_combination Int.emod_add_mul_ediv (x*c) B-Int.emod_add_mul_ediv (y*c) B
  obtain ⟨m,u⟩ := diff a (congrArg Prod.fst s)
  obtain ⟨j,v⟩ := diff b (congrArg Prod.snd s)
  refine ⟨x-y,_,_,sub_ne_zero.mpr ne,?_,m,j,u,v⟩
  have h1 := mem_Icc.mp hx
  have h2 := mem_Icc.mp hy
  exact abs_le.mpr (by omega)

#print axioms grid

end ThreeCubesResearch.RootBarrier
