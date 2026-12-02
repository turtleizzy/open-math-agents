import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A fixed-target counting criterion from the gaps between consecutive
integer cubes in a prescribed residue class.

The finite discrepancy and its one-sided bounds below follow directly
from integer floors, the factorization of a difference of cubes, and a
count of compatible residue classes. The estimate required to obtain a
strict saving for arbitrary admissible noncubes is open. Browning and
Wilsch, "Integral points on cubic surfaces: heuristics and numerics",
Heuristic 5.2, predict fixed-target logarithmic growth
(https://doi.org/10.1007/s00029-025-01074-1). Wang's result on almost all
targets assumes Ratios Conjectures (https://arxiv.org/abs/2108.03398).
Neither result supplies the needed fixed-target bound. -/
namespace ThreeCubesResearch.AnalyticCriterion

open scoped BigOperators

/-- Definitionally the integer predicate in the three-cubes problem. -/
abbrev Represents (n : ℤ) : Prop := ∃ x y z : ℤ, n=x^3+y^3+z^3

noncomputable def endpoint (m c t : ℤ) : ℝ :=
  (((t : ℝ)^((3:ℝ)⁻¹))-(c:ℝ))/(m:ℝ)

noncomputable def discrepancy (n m x y c : ℤ) : ℝ :=
  let t := x^3+y^3-n
  Int.fract (endpoint m c t) - Int.fract (endpoint m c (t-m))

private theorem cube_root_eq {t : ℤ} (ht : 0 ≤ t) :
    ((t : ℝ)^((3:ℝ)⁻¹))^3=(t : ℝ) :=
  Real.rpow_inv_natCast_pow (by exact_mod_cast ht) (by decide : (3:ℕ) ≠ 0)

private theorem within_mod {a b m : ℤ} (hm : 0 < m) (hc : a ≡ b [ZMOD m])
    (h₁ : b-m < a) (h₂ : a ≤ b) : a=b := by
  obtain ⟨k,h⟩ := hc.dvd
  have hk : 0 ≤ k := by by_contra! hn; nlinarith [mul_neg_of_pos_of_neg hm hn]
  have hl : k < 1 := by by_contra! hn; nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hn)]
  have : k=0 := by omega
  simp [this] at h
  omega

theorem floor_identity {n m x y c : ℤ} (hm : 0 < m) (ht : m ≤ x^3+y^3-n)
    (hc : c^3 ≡ x^3+y^3-n [ZMOD m]) (hn : ¬ Represents n) :
    ⌊endpoint m c (x^3+y^3-n)⌋ = ⌊endpoint m c (x^3+y^3-n-m)⌋ := by
  let t := x^3+y^3-n
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := cube_root_eq (show 0 ≤ t-m by dsimp [t]; omega)
  have h2 := cube_root_eq (show 0 ≤ t by dsimp [t]; omega)
  have odd : Odd 3 := by decide
  have hl : endpoint m c (t-m) ≤ endpoint m c t := by
    apply div_le_div_of_nonneg_right _ hm'.le
    apply sub_le_sub_right
    apply odd.pow_le_pow.mp
    rw [h1,h2]; exact_mod_cast (by omega : t-m ≤ t)
  let j := ⌊endpoint m c t⌋
  by_contra he
  have hj : endpoint m c (t-m) < j := Int.floor_lt.mp
    (lt_of_le_of_ne (Int.floor_le_floor hl) (Ne.symm he))
  have hj' := Int.floor_le (endpoint m c t)
  change _ ≤ (endpoint m c t) at hj'
  have l : ((t-m:ℤ):ℝ)^((3:ℝ)⁻¹) < (m*j+c:ℤ) := by
    change (_-_) / _ < _ at hj
    push_cast
    have h := (div_lt_iff₀ hm').mp hj
    push_cast at h
    linarith [mul_comm (j:ℝ) (m:ℝ)]
  have r : ((m*j+c:ℤ):ℝ) ≤ (t:ℝ)^((3:ℝ)⁻¹) := by
    change (j:ℝ) ≤ (_-_) / _ at hj'
    push_cast
    have h := (le_div_iff₀ hm').mp hj'
    linarith [mul_comm (j:ℝ) (m:ℝ)]
  have l' := odd.pow_lt_pow.mpr l
  have r' := odd.pow_le_pow.mpr r
  rw [h1] at l'; rw [h2] at r'
  have lc : t-m < (m*j+c)^3 := by exact_mod_cast l'
  have rc : (m*j+c)^3 ≤ t := by exact_mod_cast r'
  have hmc : m*j+c ≡ c [ZMOD m] := Int.modEq_of_dvd ⟨-j,by ring⟩
  have heq := within_mod hm ((hmc.pow 3).trans hc) lc rc
  apply hn
  exact ⟨x,y,-(m*j+c),by linear_combination heq⟩

private theorem width {t m c H : ℤ} (hm : 0 < m) (hH : 0 < H)
    (ht : m ≤ t) (hmax : t ≤ (3*H)^3) :
    1/(27*(H:ℝ)^2) ≤ endpoint m c t - endpoint m c (t-m) := by
  let a := (((t-m:ℤ):ℝ)^((3:ℝ)⁻¹))
  let b := ((t:ℝ)^((3:ℝ)⁻¹))
  have ha : 0 ≤ a := Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ t-m)) _
  have hb : 0 ≤ b := Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ t)) _
  have ha3 : a^3 = (t:ℝ)-m := by simpa [a] using cube_root_eq (show 0 ≤ t-m by omega)
  have hb3 : b^3 = (t:ℝ) := cube_root_eq (show 0 ≤ t by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have h27 : 0 < 27*(H:ℝ)^2 := by positivity
  have hab : a ≤ b := (show Odd 3 by decide).pow_le_pow.mp (by rw [ha3,hb3]; linarith)
  have hbH : b ≤ 3*(H:ℝ) := (show Odd 3 by decide).pow_le_pow.mp (by rw [hb3]; exact_mod_cast hmax)
  have h1 := mul_le_mul hab hab ha hb
  have h2 := mul_le_mul_of_nonneg_right hab hb
  have h3 := mul_le_mul hbH hbH hb (by positivity)
  have hsum : a^2+a*b+b^2 ≤ 27*(H:ℝ)^2 := by nlinarith
  have hcub : (b-a)*(a^2+a*b+b^2)=(m:ℝ) := by linear_combination hb3-ha3
  change _ ≤ (b-_)/_-(a-_)/_
  rw [← sub_div,sub_sub_sub_cancel_right,div_le_div_iff₀ h27 hm']
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab)]

/-- A putative counterexample forces a positive fractional-part discrepancy
at every locally compatible pair, uniformly in the modulus. -/
theorem lower_bound {n m x y c H : ℤ} (hm : 0 < m) (hH : 0 < H)
    (ht : m ≤ x^3+y^3-n) (hmax : x^3+y^3-n ≤ (3*H)^3)
    (hc : c^3 ≡ x^3+y^3-n [ZMOD m]) (hn : ¬Represents n) :
    1/(27*(H:ℝ)^2) ≤ discrepancy n m x y c := by
  dsimp only [discrepancy,Int.fract]
  rw [floor_identity hm ht hc hn,sub_sub_sub_cancel_right]
  exact width hm hH ht hmax

/-- Compatible triples of residues, using the sign convention x³+y³-z³=n. -/
def localClasses (n : ℤ) (m : ℕ) : Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.filter fun v => (v.2.2:ℤ)^3 ≡ (v.1:ℤ)^3+(v.2.1:ℤ)^3-n [ZMOD (m:ℤ)]

def sample {m B : ℕ} (r : Fin m) (i : Fin B) : ℤ := (m:ℤ)*((B:ℤ)+i)+r

private theorem sample_bounds {m B : ℕ} (r : Fin m) (i : Fin B) :
    (m:ℤ)*B ≤ sample r i ∧ sample r i ≤ 2*((m:ℤ)*B) := by
  have hr : (r:ℤ) < m := by exact_mod_cast r.isLt
  have hi : (i:ℤ)+1 ≤ B := by exact_mod_cast i.isLt
  have hm : (0:ℤ) ≤ m := by positivity
  have hi' : (0:ℤ) ≤ i := by positivity
  have hr' : (0:ℤ) ≤ r := by positivity
  unfold sample
  constructor
  · nlinarith [mul_nonneg hm hi']
  · nlinarith [mul_le_mul_of_nonneg_left hi hm]

private theorem sample_congr {m B : ℕ} (r : Fin m) (i : Fin B) :
    sample r i ≡ (r:ℤ) [ZMOD (m:ℤ)] :=
  Int.modEq_of_dvd ⟨-((B:ℤ)+i),by unfold sample; ring⟩

noncomputable def block (n : ℤ) (m B : ℕ) : ℝ :=
  ∑ v ∈ localClasses n m, ∑ i : Fin B, ∑ j : Fin B,
    discrepancy n m (sample v.1 i) (sample v.2.1 j) v.2.2

/-- Every counterexample contributes at least the local density divided by
27 to the fractional-part discrepancy on each box [mB,2mB)². -/
theorem block_lower {n : ℤ} {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (hnB : (m:ℤ)+|n| ≤ ((m:ℤ)*B)^3) (hn : ¬ Represents n) :
    ((localClasses n m).card:ℝ)/(27*(m:ℝ)^2) ≤ block n m B := by
  let H : ℤ := (m:ℤ)*B
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hH : 0 < H := by dsimp [H]; positivity
  have bound (v : Fin m × Fin m × Fin m) (hv : v ∈ localClasses n m) (i j : Fin B) :
      1/(27*(H:ℝ)^2) ≤ discrepancy n m (sample v.1 i) (sample v.2.1 j) v.2.2 := by
    let x := sample v.1 i
    let y := sample v.2.1 j
    have hx : H≤x ∧ x≤2*H := sample_bounds _ _
    have hy : H≤y ∧ y≤2*H := sample_bounds _ _
    have odd : Odd 3 := by decide
    have hu : 0≤H^3 := by positivity
    have h₁ : (m:ℤ)≤x^3+y^3-n := by
      change (m:ℤ)+|n|≤H^3 at hnB
      linarith [odd.pow_le_pow.mpr hx.1,odd.pow_le_pow.mpr hy.1,le_abs_self n]
    have h₂ : x^3+y^3-n≤(3*H)^3 := by
      change (m:ℤ)+|n|≤H^3 at hnB
      nlinarith [odd.pow_le_pow.mpr hx.2,odd.pow_le_pow.mpr hy.2,neg_le_abs n]
    have hc := (Finset.mem_filter.mp hv).2
    apply lower_bound hm' hH h₁ h₂ _ hn
    exact hc.trans ((((sample_congr v.1 i).pow 3).add ((sample_congr v.2.1 j).pow 3)).sub_right n).symm
  unfold block
  calc
    _ = ∑ _v ∈ localClasses n m, ∑ _i : Fin B, ∑ _j : Fin B, 1/(27*(H:ℝ)^2) := by
      simp [H,Finset.sum_const,nsmul_eq_mul]
      have hmR : (m:ℝ)≠0 := by positivity
      have hBR : (B:ℝ)≠0 := by positivity
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => bound v hv i j

/-- A strict saving over a finite collection of disjoint dyadic boxes
suffices for an integral point on the original fixed-target surface. -/
theorem of_dyadic_saving {n : ℤ} {m B J : ℕ} (hm : 0 < m) (hB : 0 < B)
    (hnB : (m:ℤ)+|n| ≤ ((m:ℤ)*B)^3)
    (h : ∑ j ∈ Finset.range J, block n m (B*2^j) <
      (J:ℝ)*((localClasses n m).card:ℝ)/(27*(m:ℝ)^2)) :
    Represents n := by
  by_contra hNI
  have hsum := Finset.sum_le_sum (s := Finset.range J) (fun j _ => by
    have hj : 1 ≤ (2:ℕ)^j := Nat.one_le_two_pow
    have hj' : B ≤ B*2^j := by simpa using Nat.mul_le_mul_left B hj
    have hjZ : (m:ℤ)*B ≤ (m:ℤ)*(B*2^j:ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hj') (by positivity)
    exact block_lower hm (Nat.mul_pos hB (by positivity)) (hnB.trans
      ((show Odd 3 by decide).pow_le_pow.mpr hjZ)) hNI)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  exact (not_lt_of_ge hsum) (by simpa [mul_div_assoc] using h)

private def sign9 (i : Fin 9) : ℤ :=
  if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then 1 else -1

private theorem sign9_cube (i : Fin 9) : (i:ℤ)^3 ≡ sign9 i [ZMOD 9] := by
  fin_cases i <;> decide

theorem local_count_114 : (localClasses 114 9).card = 27 := by
  let A := Finset.univ.filter (fun i : Fin 9 => i.val % 3 = 2)
  let C := Finset.univ.filter (fun i : Fin 9 => i.val % 3 = 1)
  have ha : A.card = 3 := by decide
  have hc : C.card = 3 := by decide
  have eq : localClasses 114 9 = A ×ˢ (A ×ˢ C) := by
    ext ⟨r,s,c⟩
    simp only [localClasses,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,A,C]
    change ((c:ℤ)^3 ≡ (r:ℤ)^3+(s:ℤ)^3-114 [ZMOD 9]) ↔ _
    have e := (((sign9_cube r).add (sign9_cube s)).sub_right 114)
    trans (sign9 c ≡ sign9 r + sign9 s - 114 [ZMOD 9])
    · exact ⟨fun h => (sign9_cube c).symm.trans (h.trans e),
        fun h => (sign9_cube c).trans (h.trans e.symm)⟩
    unfold sign9 Int.ModEq
    split_ifs <;> omega
  rw [eq,Finset.card_product,Finset.card_product,ha,hc]

open Classical

/-- On one box, each interval has width at most 1/(3 B²). A hit at its
upper endpoint saves at least one from the fractional-part discrepancy. -/
private theorem upper_one {n x y B : ℤ} (hB : 0 < B) (ht : B^3+1 ≤ x^3+y^3-n) :
    discrepancy n 1 x y 0 ≤ 1/(3*(B:ℝ)^2) -
      (if _h : ∃ z : ℤ, z^3=x^3+y^3-n then (1:ℝ) else 0) := by
  classical
  let t := x^3+y^3-n
  let a := endpoint 1 0 (t-1)
  let b := endpoint 1 0 t
  have hB3 : 0 ≤ B^3 := by positivity
  have ha3 : a^3=(t:ℝ)-1 := by simpa [a,endpoint] using cube_root_eq (show 0 ≤ t-1 by dsimp [t]; omega)
  have hb3 : b^3=(t:ℝ) := by simpa [b,endpoint] using cube_root_eq (show 0 ≤ t by dsimp [t]; omega)
  have odd : Odd 3 := by decide
  have hBa : (B:ℝ)≤a := odd.pow_le_pow.mp (by rw [ha3]; change _ ≤ ((x^3+y^3-n:ℤ):ℝ)-1; exact_mod_cast (by omega : B^3≤x^3+y^3-n-1))
  have hab : a < b := odd.pow_lt_pow.mp (by rw [ha3,hb3]; linarith)
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have ha := hBr.le.trans hBa
  have hb := ha.trans hab.le
  have hs : 3*(B:ℝ)^2 ≤ a^2+a*b+b^2 := by
    nlinarith [mul_le_mul hBa hBa hBr.le ha, mul_le_mul hBa (hBa.trans hab.le) hBr.le ha,
      mul_le_mul (hBa.trans hab.le) (hBa.trans hab.le) hBr.le hb]
  have wid : b-a ≤ 1/(3*(B:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).2
    have e : (b-a)*(a^2+a*b+b^2)=1 := by linear_combination hb3-ha3
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab.le)]
  change Int.fract b - Int.fract a ≤ _
  rw [Int.fract,Int.fract]
  split_ifs with hit
  · obtain ⟨z,hz⟩ := hit
    have be : b=(z:ℝ) := odd.pow_injective (by change b^3=(z:ℝ)^3; rw [hb3]; exact_mod_cast hz.symm)
    have fa : ⌊a⌋ < z := Int.floor_lt.mpr (be ▸ hab)
    have gap : (⌊a⌋:ℝ)+1≤z := by exact_mod_cast fa
    rw [be] at wid ⊢
    rw [Int.floor_intCast]
    linarith
  · have hf : (⌊a⌋:ℝ)≤⌊b⌋ := by exact_mod_cast Int.floor_le_floor hab.le
    linarith

set_option maxHeartbeats 650000 in
/-- An explicit unbounded family of targets satisfying a strict saving in
one box. For k≥5 the target (k−1)³−6k lies between consecutive cubes. -/
theorem example_saving (k : ℕ) (hk : 5 ≤ k) :
    let n := ((k:ℤ)-1)^3-6*k
    ((k:ℤ)-2)^3 < n ∧ n < ((k:ℤ)-1)^3 ∧ block n 1 k ≤ -2/3 := by
  let n := ((k:ℤ)-1)^3-6*k
  have hp : (0:ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk' : (5:ℤ)≤k := by exact_mod_cast hk
  change ((k:ℤ)-2)^3 < n ∧ n < ((k:ℤ)-1)^3 ∧ _
  refine ⟨by dsimp [n]; nlinarith [mul_nonneg (sub_nonneg.mpr hk') hp.le],
    by dsimp [n]; linarith,?_⟩
  have range_bound (i j : Fin k) :
      (k:ℤ)^3+1 ≤ ((k:ℤ)+i)^3+((k:ℤ)+j)^3-n := by
    have hi : (k:ℤ) ≤ k+i := by simp
    have hj : (k:ℤ) ≤ k+j := by simp
    dsimp [n]
    nlinarith [(show Odd 3 by decide).pow_le_pow.mpr hi,(show Odd 3 by decide).pow_le_pow.mpr hj,
      sq_nonneg (k:ℤ)]
  let o : Fin k := ⟨0,by omega⟩
  have bnd (i j : Fin k) : discrepancy n 1 ((k:ℤ)+i) ((k:ℤ)+j) 0 ≤
      1/(3*(k:ℝ)^2) - (if i=o ∧ j=o then 1 else 0) := by
    have h := upper_one hp (range_bound i j)
    simp only [Int.cast_natCast] at h
    split_ifs with he
    · obtain ⟨rfl,rfl⟩ := he
      have ex : ∃ z : ℤ, z^3=(k+(o:ℤ))^3+(k+(o:ℤ))^3-n := ⟨k+1,by simp [n,o]; ring⟩
      rw [dif_pos ex] at h
      exact h
    · split_ifs at h <;> linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin k) _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin k) _ => bnd i j)
  have hclasses : localClasses n 1=Finset.univ := by ext v; simp [localClasses,Int.ModEq]
  unfold block
  rw [hclasses]
  rw [show (Finset.univ : Finset (Fin 1 × Fin 1 × Fin 1))={(0,0,0)} by decide,Finset.sum_singleton]
  change ∑ i : Fin k, ∑ j : Fin k, discrepancy n 1 _ _ 0 ≤ _
  change ∑ i : Fin k, ∑ j : Fin k, discrepancy n 1 (1*((k:ℤ)+i)+0) (1*((k:ℤ)+j)+0) 0 ≤ _
  simp only [one_mul,add_zero]
  have c : (∑ i : Fin k, ∑ j : Fin k, (if i=o ∧ j=o then (1:ℝ) else 0))=1 := by
    simp [ite_and]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,c] at hsum
  calc
    _ ≤ _ := hsum
    _ = -(2:ℝ)/3 := by
      have h0 : (k:ℝ)≠0 := by positivity
      field_simp
      ring

end ThreeCubesResearch.AnalyticCriterion
