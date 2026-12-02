import HBMTranslatedPrimitiveComparison
import HBMTranslatedDensityWeights

/-! Replacing the exact residue-class lengths by the side length divided by
the removed common divisor in the primitive Type I main term. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRowArea
open scoped Classical
open Finset NumberField PrimeDenominatorForms HBMTranslatedScaledBox HBMTranslatedPrimitiveComparison HBMTranslatedDensityWeights
open HBMTranslatedRegularIdeals

theorem span_error (X : ℕ) {m v : ℕ} (mp : 0 < m) (vm : v < m) :
    |(spanLen X m v:ℝ)-(X:ℝ)/m|≤1 := by
  have near : X ≤ m*spanLen X m v+m ∧ m*spanLen X m v≤X+m := by
    by_cases vx : v<X
    · rw [spanLen,if_pos vx,mul_add,mul_one]
      have eq := Nat.mod_add_div (X-1-v) m
      have lt := Nat.mod_lt (X-1-v) mp
      omega
    · simp [spanLen,vx];omega
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  have h1 : (X:ℝ)≤(m:ℝ)*spanLen X m v+m := by exact_mod_cast near.1
  have h2 : (m:ℝ)*spanLen X m v≤(X:ℝ)+m := by exact_mod_cast near.2
  rw [abs_le]
  constructor
  · apply (le_sub_comm.2 ?_)
    apply (div_le_iff₀ mr).2
    linarith
  · apply (sub_le_iff_le_add.2 ?_)
    have eq : (1:ℝ)+X/m=(m+X)/m := by field_simp
    rw [eq]
    apply (le_div_iff₀ mr).2
    linarith

theorem area_error (X Y : ℕ) {m u v : ℕ} (mp : 0 < m) (um : u < m) (vm : v < m) :
    |(spanLen X m u:ℝ)*spanLen Y m v-(X:ℝ)*Y/(m:ℝ)^2|≤((X:ℝ)+Y)/m+1 := by
  let x := (X:ℝ)/m
  let y := (Y:ℝ)/m
  let ex := (spanLen X m u:ℝ)-x
  let ey := (spanLen Y m v:ℝ)-y
  have hx : |ex|≤1 := span_error X mp um
  have hy : |ey|≤1 := span_error Y mp vm
  have xn : 0≤x := by dsimp [x];positivity
  have yn : 0≤y := by dsimp [y];positivity
  have eq : (spanLen X m u:ℝ)*spanLen Y m v-(X:ℝ)*Y/(m:ℝ)^2=ex*y+x*ey+ex*ey := by
    dsimp [ex,ey,x,y]
    rw [sq,←div_div];ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) (le_refl _)).trans
  simp only [abs_mul,abs_of_nonneg xn,abs_of_nonneg yn]
  have m1 := mul_le_mul_of_nonneg_right hx yn
  have m2 := mul_le_mul_of_nonneg_left hy xn
  have m3 := mul_le_mul hx hy (abs_nonneg _) zero_le_one
  calc
    _ ≤ 1*y+x*1+1*1 := add_le_add (add_le_add m1 m2) m3
    _ = _ := by dsimp [x,y];ring

def area (q X Y m M : ℕ) : ℝ := if M.Coprime m then
  (X:ℝ)*Y/(m:ℝ)^2*((Nat.gcd q m:ℝ)/q) else 0

theorem main_error {q m : ℕ} (qp : 0<q) (mp : 0 < m) (M X Y : ℕ) (r s : ℤ) :
    |main q X Y m M r s-area q X Y m M| ≤ (((X:ℝ)+Y)/m+1)*((Nat.gcd q m:ℝ)/q) := by
  by_cases cp : M.Coprime m
  · let : NeZero m := ⟨mp.ne'⟩
    let unit := (ZMod.isUnit_iff_coprime M m).2 cp
    let g := Nat.gcd q m
    let h := q/g
    have hp : 0<h := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q m)) qp
    have eq : (g:ℝ)*(h:ℝ)=q := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left q m)
    have gr : 0<(g:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left m qp
    have hr : 0<(h:ℝ) := by exact_mod_cast hp
    have ratio : (1:ℝ)/(h:ℝ)=(g:ℝ)/q := by rw [←eq];field_simp
    rw [main,dif_pos unit,area,if_pos cp]
    let u := start m M r unit
    let v := start m M s unit
    change |(spanLen X m u:ℝ)*spanLen Y m v/h-(X:ℝ)*Y/(m:ℝ)^2*((g:ℝ)/q)|≤_
    rw [div_eq_mul_one_div _ (h:ℝ),ratio,←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(g:ℝ)/q)]
    exact mul_le_mul_of_nonneg_right (area_error X Y mp (ZMod.val_lt _) (ZMod.val_lt _)) (by positivity)
  · rw [main,dif_neg (fun u => cp ((ZMod.isUnit_iff_coprime M m).1 u)),area,if_neg cp,sub_zero,abs_zero]
    positivity

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K

theorem weighted_area_error (ai : a≠0) (ideals : Finset (Ideal O)) {m M Q : ℕ} (mp : 0 < m)
    (reg : ∀ I∈ideals,Regular a b c d I M Q) (l X Y : ℕ) (r s : ℤ) :
    ∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*|main I.absNorm X Y m M r s-area I.absNorm X Y m M| ≤
      (((X:ℝ)+Y)/m+1)*(cap (2*Q) l:ℝ)*((m.divisors.card:ℝ)*∑ h ∈ Icc 1 (2*Q),1/(h:ℝ)) := by
  let E : ℝ := ((X:ℝ)+Y)/m+1
  calc
    _ ≤ ∑ I ∈ ideals,E*((I.absNorm.divisors.card:ℝ)^l*((Nat.gcd I.absNorm m:ℝ)/I.absNorm)) := by
      apply sum_le_sum
      intro I hi
      apply (mul_le_mul_of_nonneg_left (main_error (reg I hi).squarefree.ne_zero.bot_lt mp M X Y r s) (by positivity)).trans
      dsimp only [E]
      rw [mul_left_comm]
    _ = E*(∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*((Nat.gcd I.absNorm m:ℝ)/I.absNorm)) := (mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (weighted_gcd a b c d ai ideals mp reg l) (by dsimp [E];positivity)
#print axioms area_error
#print axioms weighted_area_error
end ThreeCubesResearch.HBMTranslatedRowArea
