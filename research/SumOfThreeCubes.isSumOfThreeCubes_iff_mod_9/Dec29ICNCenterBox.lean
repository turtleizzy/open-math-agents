import Mathlib

/-! A scalar lift using one congruence and a two dimensional pigeonhole. -/
namespace ThreeCubesResearch.ICN.Center

open Finset

variable {R V M D : ℤ}

theorem small_pair (r : 0 ≤ R) (v : 0 < V) (m : 0 ≤ M) (d : 0 < D)
    (fit : D*(4*R*M/(D*V)+1) < (R+1)^2)
    {C F : ℤ} (c : |C| ≤ M) (f : |F| ≤ M) (a b : ℤ) :
    ∃ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ |i| ≤ R ∧ |j| ≤ R ∧
      D ∣ a*i+b*j ∧ |C*i+F*j| < D*V := by
  let S := Icc (0:ℤ) R
  let T := Ico (0:ℤ) D
  let U := Icc (0:ℤ) (4*R*M/(D*V))
  let eq (x : ℤ × ℤ) := a*x.1+b*x.2
  let ht (x : ℤ × ℤ) := C*x.1+F*x.2+2*R*M
  let tag (x : ℤ × ℤ) := (eq x%D,ht x/(D*V))
  have pos := mul_pos d v
  have non : 0 ≤ 4*R*M/(D*V) := Int.ediv_nonneg (by positivity) pos.le
  have small (x : ℤ × ℤ) (hx : x ∈ S ×ˢ S) : 0 ≤ ht x ∧ ht x ≤ 4*R*M := by
    obtain ⟨u,w⟩ := mem_product.mp hx
    obtain ⟨p,q⟩ := mem_Icc.mp u
    obtain ⟨l,k⟩ := mem_Icc.mp w
    have i := mul_le_mul c q p m
    have j := mul_le_mul f k l m
    rw [←abs_of_nonneg p, ←abs_mul] at i
    rw [←abs_of_nonneg l, ←abs_mul] at j
    obtain ⟨ci,di⟩ := abs_le.mp i
    obtain ⟨fj,gj⟩ := abs_le.mp j
    unfold ht
    constructor <;> nlinarith
  have mem (x : ℤ × ℤ) (hx : x ∈ S ×ˢ S) : tag x ∈ T ×ˢ U := by
    obtain ⟨p,q⟩ := small x hx
    refine mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ d.ne',?_⟩,
      mem_Icc.mpr ⟨Int.ediv_nonneg p pos.le,Int.ediv_le_ediv pos q⟩⟩
    exact Int.emod_lt_of_pos _ d
  have card : (T ×ˢ U).card < (S ×ˢ S).card := by
    unfold S T U
    rw [card_product,card_product,Int.card_Icc,Int.card_Icc,Int.card_Ico]
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,Nat.cast_mul,sub_zero,sub_zero,sub_zero,
      Int.toNat_of_nonneg d.le,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    nlinarith
  obtain ⟨x,hx,y,hy,ne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=tag) card mem
  obtain ⟨w,z⟩ := Prod.mk.inj h
  refine ⟨x.1-y.1,x.2-y.2,?_,?_,?_,?_,?_⟩
  · by_contra! p
    exact ne (Prod.ext (by omega) (by omega))
  · obtain p := mem_Icc.mp (mem_product.mp hx).1
    obtain q := mem_Icc.mp (mem_product.mp hy).1
    exact abs_le.mpr (by omega)
  · obtain p := mem_Icc.mp (mem_product.mp hx).2
    obtain q := mem_Icc.mp (mem_product.mp hy).2
    exact abs_le.mpr (by omega)
  · use eq x / D - eq y / D
    have dx := Int.emod_add_mul_ediv (eq x) D
    have dy := Int.emod_add_mul_ediv (eq y) D
    rw [w] at dx
    unfold eq at *
    linear_combination dy-dx
  · have x1 := Int.ediv_mul_le (ht x) pos.ne'
    have x2 := Int.lt_ediv_add_one_mul_self (ht x) pos
    have y1 := Int.ediv_mul_le (ht y) pos.ne'
    have y2 := Int.lt_ediv_add_one_mul_self (ht y) pos
    rw [z] at x1 x2
    unfold ht at x1 x2 y1 y2
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem small_lift (r : 0 ≤ R) (v : 0 < V) (m : 0 ≤ M) (d : 0 < D)
    (fit : D*(4*R*M/(D*V)+1) < (R+1)^2)
    {C F : ℤ} (c : |C| ≤ M) (f : |F| ≤ M)
    {B S X Y a b : ℤ} (u : C = D*S*X + B*a) (w : F = D*S*Y+B*b) :
    ∃ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ |i| ≤ R ∧ |j| ≤ R ∧
      B ∣ k-S*(X*i+Y*j) ∧ |k| < V := by
  obtain ⟨i,j,nz,hi,hj,⟨t,ht⟩,bd⟩ := small_pair r v m d fit c f a b
  refine ⟨i,j,S*(X*i+Y*j)+B*t,nz,hi,hj,⟨t,by ring⟩,?_⟩
  apply lt_of_mul_lt_mul_left _ d.le
  rw [←abs_of_pos d, ←abs_mul,abs_of_pos d]
  rwa [show D*(S*(X*i+Y*j)+B*t)=C*i+F*j by rw [u,w]; linear_combination -B*ht]

#print axioms small_pair
#print axioms small_lift

end ThreeCubesResearch.ICN.Center
