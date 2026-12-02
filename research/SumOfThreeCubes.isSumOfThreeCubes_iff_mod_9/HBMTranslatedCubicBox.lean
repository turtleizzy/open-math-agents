import HBMTranslatedLocalDensity
import HBMTranslatedDiscrepancy

/-! Actual local zero counts of a translated cubic in incomplete boxes. -/
namespace ThreeCubesResearch.HBMTranslatedCubicBox
open HBMTranslatedLocalDensity HBMTranslatedDiscrepancy Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def rootSet (a b c d : F) : Finset F := univ.filter (fun t => form a b c d t 1=0)

def rowCount (a b c d M r s : F) (A B y : ℤ) : ℕ :=
  ((Ico A B).filter (fun x : ℤ =>
    form a b c d (r+M*x) (s+M*y)=0 ∧ ((r+M*x)≠0 ∨ (s+M*y)≠0))).card

private theorem row_identity (a b c d M r s : F) (hM : M≠0)
    (A B y : ℤ) (hY : s+M*(y:F)≠0) :
    rowCount a b c d M r s A B y =
      ∑ t ∈ rootSet a b c d,residueCount A B p (((t*(s+M*(y:F))-r)/M).val:ℤ) := by
  let Y := s+M*(y:F)
  let slope (x : ℤ) : F := (r+M*(x:F))/Y
  have yh : Y≠0 := hY
  have homogeneous (x : ℤ) : form a b c d (r+M*(x:F)) Y = Y^3*form a b c d (slope x) 1 := by
    unfold form slope
    field_simp [yh]
  have zero (x : ℤ) : form a b c d (r+M*(x:F)) Y=0 ↔ slope x ∈ rootSet a b c d := by
    simp [homogeneous,rootSet,yh]
  have eqs : rowCount a b c d M r s A B y=((Ico A B).filter (fun x => slope x ∈ rootSet a b c d)).card := by
    unfold rowCount
    congr 1
    ext x
    simp only [mem_filter]
    simp [←zero,hY,Y]
  rw [eqs,←sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro t _
  unfold residueCount
  congr 1
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro _
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
  dsimp only [slope]
  rw [div_eq_iff yh,eq_div_iff hM]
  constructor <;> intro e <;> linear_combination e

private theorem zero_row (a b c d M r s : F) (ha : a≠0)
    (A B y : ℤ) (hy : s+M*(y:F)=0) : rowCount a b c d M r s A B y=0 := by
  simp [rowCount,hy,form,ha]

/-- Uniform in the prime, the translation and the row set. The expected count per
nonsingular row is the number of distinct projective roots times the interval length
divided by the prime. The error is at most three times the number of those rows. -/
theorem prime_box_discrepancy (a b c d M r s : F) (ha : a≠0) (hM : M≠0)
    (A B : ℤ) (hab : A≤B) (rows : Finset ℤ) :
    let active := rows.filter (fun y : ℤ => s+M*(y:F)≠0)
    let roots := rootSet a b c d
    |(∑ y ∈ rows,(rowCount a b c d M r s A B y:ℚ))-
      roots.card*active.card*(((B:ℚ)-A)/p)| ≤ 3*active.card := by
  dsimp only
  let active := rows.filter (fun y : ℤ => s+M*(y:F)≠0)
  let roots := rootSet a b c d
  have hsum : (∑ y ∈ rows,(rowCount a b c d M r s A B y:ℚ)) =
      ∑ t ∈ roots,∑ y ∈ active,(residueCount A B p (((t*(s+M*(y:F))-r)/M).val:ℤ):ℚ) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ y ∈ active,(rowCount a b c d M r s A B y:ℚ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro y hyr h
        have hy : s+M*(y:F)=0 := by simpa [active,hyr] using h
        simp [zero_row a b c d M r s ha A B y hy]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y h
        rw [row_identity a b c d M r s hM A B y (Finset.mem_filter.1 h).2,Nat.cast_sum]
  have hroots : roots.card≤3 := by
    have : Fintype.card (Roots a b c d)=roots.card := by simp [Roots,roots,rootSet,Fintype.card_subtype]
    exact this ▸ at_most_three (b:=b) (c:=c) (d:=d) ha
  have qpos : 0<(p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have each (t : F) := graph_error hab qpos active (fun y => (((t*(s+M*(y:F))-r)/M).val:ℤ))
  rw [hsum]
  change |_-(roots.card:ℚ)*active.card*(((B:ℚ)-A)/p)| ≤ _
  have main : (roots.card:ℚ)*active.card*(((B:ℚ)-A)/p)=
      ∑ _t ∈ roots,(active.card:ℚ)*(((B:ℚ)-A)/p) := by simp [mul_assoc]
  rw [main,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _t ∈ roots,(active.card:ℚ) := Finset.sum_le_sum (fun t _ => by simpa using each t)
    _ = (roots.card:ℚ)*active.card := by simp
    _ ≤ 3*(active.card:ℚ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hroots) (by positivity)

#print axioms prime_box_discrepancy
end ThreeCubesResearch.HBMTranslatedCubicBox
