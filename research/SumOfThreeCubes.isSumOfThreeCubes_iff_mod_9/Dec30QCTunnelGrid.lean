import Dec30QCTunnelVec

/-! A counting bound gives two independent short projected directions at each balanced site. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Finset

theorem grid (hy : 0 < Y) (pc : 0 < C) (hl : C < L) (a b : ℤ) :
    ∃ x y : ℤ, (x≠0 ∨ y≠0) ∧ |x| ≤ L*Y ∧ |y| ≤ L*Y ∧
      C*|x| ≤ Y ∧ (↑(Y^2:ℕ):ℤ) ∣ x*a-y*b := by
  let B := (↑(Y^2:ℕ):ℤ)
  have py : (0:ℤ) < Y := by exact_mod_cast hy
  have pb : 0 < B := by unfold B; positivity
  have pl := pc.trans hl
  let S := Icc (0:ℤ) (L*Y)
  let R := Ico (0:ℤ) B
  let T := Icc (0:ℤ) (C*L)
  let f (v : Pt) := v.1*a-v.2*b
  let g (x : ℤ) := C*x/Y
  have size : (R ×ˢ T).card < (S ×ˢ S).card := by
    unfold S R T
    rw [card_product,card_product,Int.card_Icc,Int.card_Icc,Int.card_Ico]
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,Nat.cast_mul,sub_zero,sub_zero,sub_zero,
      Int.toNat_of_nonneg pb.le,Int.toNat_of_nonneg (by positivity),
      Int.toNat_of_nonneg (by positivity)]
    have m : C*L+1 ≤ L^2 := by nlinarith
    have e := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (Y:ℤ)^2)
    unfold B
    push_cast
    nlinarith [mul_pos pl py]
  have mem (v : Pt) (h : v ∈ S ×ˢ S) : (f v % B,g v.1) ∈ R ×ˢ T := by
    have t := Int.emod_lt (f v) pb.ne'
    rw [Int.natAbs_of_nonneg pb.le] at t
    obtain ⟨u,l⟩ := mem_Icc.mp ((mem_product.mp h).1)
    refine mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ pb.ne',t⟩,
      mem_Icc.mpr ⟨Int.ediv_nonneg (mul_nonneg pc.le u) py.le,?_⟩⟩
    have d : g v.1 < C*L+1 :=
      (Int.ediv_lt_iff_lt_mul py).mpr (by linarith [mul_le_mul_of_nonneg_left l pc.le])
    omega
  obtain ⟨v,hv,w,hw,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun v => (f v % B,g v.1)) size mem
  simp only [mem_product,S,mem_Icc] at hv hw
  refine ⟨v.1-w.1,v.2-w.2,?_,abs_le.mpr (by omega),abs_le.mpr (by omega),?_,?_⟩
  · by_contra! h
    exact ne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  · have d : g v.1=g w.1 := congrArg Prod.snd e
    have lo (z : ℤ) : g z*Y ≤ C*z := Int.ediv_mul_le _ py.ne'
    have hi (z : ℤ) : C*z < (g z+1)*Y := Int.lt_ediv_add_one_mul_self _ py
    have a := lo v.1
    have b := hi v.1
    rw [d] at a b
    rw [← abs_of_pos pc,← abs_mul]
    exact abs_le.mpr ⟨by linarith [hi w.1],by linarith [lo w.1]⟩
  · have h : B ∣ f v-f w := Int.modEq_iff_dvd.mp
      (show f w ≡ f v [ZMOD B] from (congrArg Prod.fst e).symm)
    rw [show (v.1-w.1)*a-(v.2-w.2)*b=f v-f w by unfold f; ring]
    exact h

theorem parallel_le {x y u v : ℤ} (e : x*v=y*u) (p : x ≠ 0) (h : |y| ≤ |x|) :
    |v| ≤ |u| := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr p)
  rw [← abs_mul,e,abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem pair (f : Firm A F C Y) (hy : 0 < Y) (pc : 0 < C) (hl : C < L) :
    ∃ u v : Pt, Fits A F L Y u ∧ Fits A F L Y v ∧ area u v ≠ 0 := by
  obtain ⟨x,y,ne,s,t,a⟩ := Switch.square_grid Y hy A (F (Y^2))
  have h : cell A F Y (x,y) := by
    unfold cell
    simpa only [sq] using a
  have col : Fits A F L Y (x,y) := ⟨h,(max_le s t).trans
    (le_mul_of_one_le_left (by positivity) (by omega))⟩
  let R := RootBarrier.slope A (F (Y^2))
  rcases le_total |y| |x| with k | k
  · obtain ⟨u,v,n,l,r,d,g⟩ := grid hy pc hl (R 2) (R 1)
    refine ⟨(x,y),(u,v),col,⟨g,max_le l r⟩,?_⟩
    intro bad
    have nx : x ≠ 0 := by rintro rfl; simp at k; tauto
    have b := parallel_le (x:=x) (v:=v) (u:=u) (sub_eq_zero.mp bad) nx k
    have p := f (u,v) g n
    change (Y:ℤ) < C*max |u| |v| at p
    rw [max_eq_left b] at p
    exact p.not_ge d
  · obtain ⟨v,u,n,r,l,d,g⟩ := grid hy pc hl (R 1) (R 2)
    have z : cell A F Y (u,v) := dvd_sub_comm.mp g
    refine ⟨(x,y),(u,v),col,⟨z,max_le l r⟩,?_⟩
    intro bad
    have ny : y ≠ 0 := by rintro rfl; simp at k; tauto
    have b := parallel_le (x:=y) (v:=u) (u:=v) (sub_eq_zero.mp bad).symm ny k
    have p := f (u,v) z (Or.symm n)
    change (Y:ℤ) < C*max |u| |v| at p
    rw [max_eq_right b] at p
    exact p.not_ge d

#print axioms pair

end
end Tunnel

end ThreeCubesResearch.QC
