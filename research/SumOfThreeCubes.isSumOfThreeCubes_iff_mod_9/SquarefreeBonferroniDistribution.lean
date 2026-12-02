import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-! The finite two-dimensional distribution estimate for any set of congruence roots. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

def coordHits (X d r : ℕ) : Finset ℕ := (Ico X (2*X)).filter (fun x => x%d=r)

theorem coord_discrepancy (X d r : ℕ) (hd : 0<d) (hr : r<d) :
    |((coordHits X d r).card : ℚ)-(X:ℚ)/d|≤1 := by
  have e : coordHits X d r=(Ico X (2*X)).filter (fun x => x≡r [MOD d]) := by
    ext x;simp only [coordHits,mem_filter,Nat.ModEq,Nat.mod_eq_of_lt hr]
  rw [e]
  have v := Nat.Ico_filter_modEq_card X (2*X) hd r
  let a : ℚ := ((X:ℚ)-r)/d
  let b : ℚ := ((2*X:ℕ)- (r:ℚ))/d
  change _ = max (⌈b⌉-⌈a⌉) 0 at v
  have dpos : (0:ℚ)<d := by exact_mod_cast hd
  have sub : b-a=(X:ℚ)/d := by dsimp [a,b];push_cast;ring
  have ab : a≤b := sub_nonneg.mp (sub ▸ div_nonneg (by positivity) dpos.le)
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono ab))] at v
  have vc := congrArg ((↑) : ℤ→ℚ) v
  push_cast at vc
  rw [vc,←sub,abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one a,Int.le_ceil b,Int.ceil_lt_add_one b,Int.le_ceil a]

def boxHits (X d : ℕ) (R : Finset (ℕ×ℕ)) :=
  ((Ico X (2*X)) ×ˢ (Ico X (2*X))).filter (fun ij => (ij.1%d,ij.2%d)∈R)

theorem distribution (X d : ℕ) (hd : 0<d) (R : Finset (ℕ×ℕ))
    (good : ∀r∈R,r.1<d ∧ r.2<d) :
    |((boxHits X d R).card:ℚ)-R.card*((X:ℚ)/d)^2|≤R.card*(2*((X:ℚ)/d)+1) := by
  let u : ℚ := X/d
  let h (r : ℕ) : ℚ := (coordHits X d r).card
  have hu : 0≤u := by dsimp [u];positivity
  have fiber (r : ℕ×ℕ) :
     (((Ico X (2*X)) ×ˢ (Ico X (2*X))).filter (fun ij => (ij.1%d,ij.2%d)=r)).card=
       (coordHits X d r.1).card*(coordHits X d r.2).card := by
    cases r with
    | mk r s =>
      rw [←card_product];congr 1;ext z
      simp [coordHits,Prod.mk.injEq,and_assoc,and_left_comm,and_comm]
  have count : ((boxHits X d R).card:ℚ)=∑r∈R,h r.1*h r.2 := by
    have c := sum_card_fiberwise_eq_card_filter ((Ico X (2*X)) ×ˢ (Ico X (2*X))) R
      (fun ij => (ij.1%d,ij.2%d))
    simp_rw [fiber] at c
    dsimp [boxHits,h];exact_mod_cast c.symm
  have term r (hr:r∈R) : |h r.1*h r.2-u^2|≤2*u+1 := by
    have a := coord_discrepancy X d r.1 hd (good r hr).1
    have b := coord_discrepancy X d r.2 hd (good r hr).2
    change |h r.1-u|≤1 at a
    change |h r.2-u|≤1 at b
    have eq : h r.1*h r.2-u^2=(h r.1-u)*(h r.2-u)+u*(h r.1-u)+u*(h r.2-u) := by ring
    rw [eq]
    calc
      _ ≤ |(h r.1-u)*(h r.2-u)| + |u*(h r.1-u)| + |u*(h r.2-u)| := by
        grw [abs_add_le,abs_add_le]
      _ ≤ _ := by
        simp only [abs_mul,abs_of_nonneg hu]
        nlinarith [mul_le_mul a b (abs_nonneg _) (by positivity),
          mul_le_mul_of_nonneg_left a hu,mul_le_mul_of_nonneg_left b hu]
  rw [count]
  change |(∑r∈R,h r.1*h r.2)-R.card*u^2|≤R.card*(2*u+1)
  rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum term)

#print axioms distribution
end ThreeCubesResearch.SquarefreeBonferroni
