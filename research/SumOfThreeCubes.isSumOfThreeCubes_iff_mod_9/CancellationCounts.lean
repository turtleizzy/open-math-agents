import Mathlib.Data.ZMod.Units
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Counting cube congruences by the low base-p digits of their coordinates. -/
namespace ThreeCubesResearch.CancellationCounts
open scoped BigOperators

abbrev V (q : ℕ) := Fin 3 → Fin q
def sumCubes (x : Fin 3 → ℤ) : ℤ := ∑ i,(x i)^3

def count (q : ℕ) (n : ℤ) : ℕ :=
  ∑ x : V q, if sumCubes (fun i => (x i).val) ≡ n [ZMOD (q:ℤ)] then 1 else 0

def goodDigit (d : V 3) : Prop := ∃ i, d i≠0
instance (d : V 3) : Decidable (goodDigit d) := inferInstanceAs (Decidable (∃ i,d i≠0))

def rows (n : ℤ) : ℕ :=
  ∑ d : V 3, if goodDigit d ∧ sumCubes (fun i => (d i).val) ≡ n [ZMOD 9] then 1 else 0

theorem digit_sum {R : Type*} [AddCommMonoid R] (m r : ℕ) (f : (Fin 3 → ℕ) → R) :
    (∑ x : V (m*r), f (fun i => (x i).val)) =
      ∑ d : V r, ∑ t : V m, f (fun i => (d i).val+r*(t i).val) := by
  classical
  let E : V r × V m ≃ V (m*r) :=
    (Equiv.prodComm _ _).trans ((Equiv.arrowProdEquivProdArrow (Fin 3)
      (fun _ => Fin m) (fun _ => Fin r)).symm.trans (Equiv.piCongrRight (fun _ => finProdFinEquiv)))
  calc
    _ = ∑ w : V r × V m, f (fun i => (E w i).val) := (E.sum_comp _).symm
    _ = _ := Fintype.sum_prod_type _

theorem repeat_sum (m q : ℕ) (f : (Fin 3 → ℤ) → ℕ)
    (period : ∀ x y : Fin 3 → ℤ, (∀ i,x i ≡ y i [ZMOD (q:ℤ)]) → f x=f y) :
    (∑ x : V (m*q), f (fun i => (x i).val)) =
      m^3 * ∑ x : V q,f (fun i => (x i).val) := by
  rw [digit_sum m q (fun x => f (fun i => (x i:ℤ)))]
  have e (d : V q) (t : V m) :
      f (fun i => (((d i).val+q*(t i).val:ℕ):ℤ))=f (fun i => (d i).val) := by
    apply period
    intro i
    rw [Nat.cast_add,Nat.cast_mul]
    exact Int.modEq_iff_dvd.mpr ⟨-((t i).val:ℤ),by ring⟩
  simp_rw [e]
  simp [V,Fintype.card_pi,Finset.mul_sum]

/-- The number of primitive low rows for each of the nine residue classes,
computed directly over 27 low triples. -/
theorem table (n : ℤ) :
    rows n=([6,6,3,1,0,0,1,3,6] : List ℕ)[(n%9).toNat]! := by
  have reduce : rows n=rows (n%9) := by
    unfold rows
    congr 1
    funext d
    split <;> split <;> simp_all [Int.ModEq]
  rw [reduce]
  have ge := Int.emod_nonneg n (by decide : (9:ℤ)≠0)
  have lt := Int.emod_lt_of_pos n (by decide : (0:ℤ)<9)
  generalize n%9=a at *
  interval_cases a <;> decide

/-- Once one coordinate has nonzero first digit, its higher digits
parametrize the entire permitted class of cubes modulo the next powers. -/
def shift {R : Type*} [CommRing R] (r t : R) : R := r^2*t+3*r*t^2+3*t^3

theorem shift_perm (k : ℕ) {r : ℕ} (hr : ¬3∣r) :
    Function.Bijective (shift (r:ZMod (3^k))) := by
  apply (Finite.injective_iff_bijective).mp
  intro x y eq
  have fac : (x-y)*((r:ZMod (3^k))^2+3*((r:ZMod (3^k))*(x+y)+x^2+x*y+y^2))=0 := by
    dsimp [shift] at eq
    linear_combination eq
  let A := (r:ZMod (3^k))*(x+y)+x^2+x*y+y^2
  let n := r^2+3*A.val
  have hn : ¬3∣n := by
    have h := (show Nat.Prime 3 by decide).not_dvd_mul hr hr
    rw [←pow_two] at h
    dsimp [n]; omega
  have cp : n.Coprime (3^k) := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hn).symm.pow_right _
  have un := (ZMod.isUnit_iff_coprime n (3^k)).mpr cp
  have hval : (n:ZMod (3^k))=(r:ZMod (3^k))^2+3*A := by simp [n]
  rw [hval] at un
  have z : x-y=0 := un.mul_right_cancel (show (x-y)*((r:ZMod (3^k))^2+3*A)=0*((r:ZMod (3^k))^2+3*A) by simpa using fac)
  exact sub_eq_zero.mp z

#print axioms digit_sum
#print axioms repeat_sum
#print axioms table
#print axioms shift_perm
end ThreeCubesResearch.CancellationCounts
