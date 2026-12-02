import SquarefreeSievePartition
import SquarefreeBonferroni

/-! Matching the finite multilinear expansion with its independent model and Boolean inputs. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

private theorem eval_insert {α : Type*} [DecidableEq α] {x : α} {P : Finset α} (hx:x∉P)
    (w : ℕ→ℝ) (f : α→ℝ) :
    evaluate (insert x P) (fun t => w t.card) f = evaluate P (fun t => w t.card) f +
      f x*evaluate P (fun t => w (t.card+1)) f := by
  simp only [evaluate,sum_powerset_insert hx,mul_sum,add_right_inj]
  apply sum_congr rfl;intro t ht
  have hn : x∉t := fun hh => hx (mem_powerset.mp ht hh)
  rw [card_insert_of_notMem hn,prod_insert hn];ring

noncomputable def degreeWeight {α : Type*} (k : ℕ) (t : Finset α) : ℝ := if t.card=k then 1 else 0

private theorem degree_zero {α : Type*} [DecidableEq α] (P : Finset α) (f : α→ℝ) :
    evaluate P (degreeWeight 0) f=1 := by
  simp [evaluate,degreeWeight,ite_mul,sum_ite_eq']

theorem subset_elementary {α : Type*} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (f : α→ℝ) (k : ℕ) : evaluate xs.toFinset (degreeWeight k) f=elementary (xs.map f) k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [evaluate,degreeWeight,elementary]
  | cons x xs ih =>
    have h := List.nodup_cons.mp nd
    cases k with
    | zero => rw [degree_zero];rfl
    | succ k =>
      have hn : x∉xs.toFinset := by simpa using h.1
      rw [List.toFinset_cons]
      change evaluate (insert x xs.toFinset) (fun t => if t.card=k+1 then 1 else 0) f = _
      rw [eval_insert hn (fun m => if m=k+1 then 1 else 0)]
      simp only [Nat.add_right_cancel_iff]
      change evaluate xs.toFinset (degreeWeight (k+1)) f + f x*evaluate xs.toFinset (degreeWeight k) f = _
      rw [ih h.2,ih h.2];rfl

theorem eval_degree {α : Type*} [DecidableEq α] (P : Finset α) (f : α→ℝ) (k : ℕ) :
    evaluate P (degreeWeight k) f=elementary (P.toList.map f) k := by
  simpa using subset_elementary P.toList P.nodup_toList f k

theorem eval_upper {α : Type*} [DecidableEq α] (P : Finset α) (f : α→ℝ) (r : ℕ) :
    evaluate P (fun t => SquarefreeSieveCoefficients.upper t.card r) f=truncation (P.toList.map f) r := by
  have w (t : Finset α) : SquarefreeSieveCoefficients.upper t.card r=
      ∑k∈range (r+1),(-1:ℝ)^k*degreeWeight k t := by
    simp [SquarefreeSieveCoefficients.upper,degreeWeight,mul_ite,sum_ite_eq,mem_range,Nat.lt_succ_iff]
  simp only [evaluate,w,sum_mul,truncation,←eval_degree]
  rw [sum_comm]
  apply sum_congr rfl;intro k hk
  simp only [evaluate,mul_sum,mul_assoc]

theorem eval_tail {α : Type*} [DecidableEq α] (P : Finset α) (f : α→ℝ) (r : ℕ) :
    evaluate P (fun t => SquarefreeSieveCoefficients.tail t.card r) f=elementary (P.toList.map f) (r+1) := eval_degree _ _ _

private theorem choose_indicator {α : Type*} (xs : List α) (hit : α→Bool) (k : ℕ) :
    elementary (xs.map (fun p => if hit p then 1 else 0)) k = ((xs.filter hit).length.choose k:ℕ) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons p xs ih =>
    cases hp:hit p <;> cases k <;> simp [hp,elementary,ih,Nat.choose_succ_succ] <;> ring

theorem bool_upper {α : Type*} [DecidableEq α] (P : Finset α) (hit : α→Bool) (r : ℕ) :
    evaluate P (fun t => SquarefreeSieveCoefficients.upper t.card (2*r)) (fun p => if hit p then 1 else 0)=
      (upper (P.toList.filter hit).length r:ℤ) := by
  rw [eval_upper];simp [truncation,choose_indicator,upper]

theorem bool_tail {α : Type*} [DecidableEq α] (P : Finset α) (hit : α→Bool) (r : ℕ) :
    evaluate P (fun t => SquarefreeSieveCoefficients.tail t.card (2*r)) (fun p => if hit p then 1 else 0)=
      ((P.toList.filter hit).length.choose (2*r+1):ℕ) := by
  rw [eval_tail];exact choose_indicator _ _ _

#print axioms eval_upper
#print axioms bool_upper
#print axioms bool_tail
end ThreeCubesResearch.SquarefreeBonferroni
