import Dec30SieveCRT
import Dec30SieveBox

/-! The single forbidden relation for the shifted product and the two coprimality conditions. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

def flag (p : ℕ) : Plane := fun x =>
  if p ∣ x.1*x.2+1 then 1 else 0

def clean (p : ℕ) : Plane := fun x =>
  if ¬p ∣ x.1 ∧ ¬p ∣ x.2 then 1 else 0

theorem flag_cast (p a b : ℕ) : flag p (a,b) =
    if (a:ZMod p)*b+1=0 then 1 else 0 := by
  rw [← Nat.cast_mul,← Nat.cast_one (R:=ZMod p),← Nat.cast_add]
  simp only [flag,ZMod.natCast_eq_zero_iff]

theorem clean_cast (p a b : ℕ) : clean p (a,b) =
    if (a:ZMod p)≠0 ∧ (b:ZMod p)≠0 then 1 else 0 := by
  simp [clean,ZMod.natCast_eq_zero_iff]

theorem flag_cycle (p : ℕ) : Cycle p (flag p) := by
  intro a b c d s t
  rw [flag_cast,flag_cast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr s,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr t]

theorem clean_cycle (p : ℕ) : Cycle p (clean p) := by
  intro a b c d s t
  rw [clean_cast,clean_cast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr s,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr t]

variable [hp : Fact p.Prime]

theorem nonzero_count : ∑ x : ZMod p, (if x≠0 then (1:ℝ) else 0) = (p:ℝ)-1 := by
  have e : (Finset.univ.filter (fun x : ZMod p => x≠0)) = (Finset.univ.erase 0) := by
    ext x
    simp
  rw [Finset.sum_boole,e,Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ,ZMod.card,Nat.cast_sub hp.out.one_le,Nat.cast_one]

theorem flag_line (x : ZMod p) :
    ∑ y : ZMod p, (if x*y+1=0 then (1:ℝ) else 0) = if x≠0 then 1 else 0 := by
  by_cases h : x=0
  · simp [h]
  have e (y : ZMod p) : x*y+1=0 ↔ y= -(1:ZMod p)/x := by
    rw [eq_div_iff h,mul_comm y x,eq_neg_iff_add_eq_zero]
  simp [e,h]

theorem flag_box : box p p (flag p) = (p:ℝ)-1 := by
  rw [←val_box,Fintype.sum_prod_type]
  simp only [flag_cast, ZMod.natCast_zmod_val,flag_line]
  exact nonzero_count

theorem clean_box : box p p (clean p) = ((p:ℝ)-1)^2 := by
  rw [←val_box,Fintype.sum_prod_type]
  have e (x : ZMod p) :
      ∑ y : ZMod p, (if x≠0 ∧ y≠0 then (1:ℝ) else 0) =
      (if x≠0 then (1:ℝ) else 0)*((p:ℝ)-1) := by
    by_cases h : x=0
    · simp [h]
    simpa [h] using (nonzero_count (p:=p))
  simp only [clean_cast,ZMod.natCast_zmod_val,e,←Finset.sum_mul,nonzero_count,pow_two]

theorem clean_of_flag (x : ℕ × ℕ) (i : p ∣ x.1*x.2+1) : clean p x=1 := by
  have j : ¬ p ∣ x.1*x.2 := fun m => hp.out.not_dvd_one ((Nat.dvd_add_right m).mp i)
  exact if_pos ⟨fun a => j (dvd_mul_of_dvd_left a _),fun a => j (dvd_mul_of_dvd_right a _)⟩

#print axioms flag_box
#print axioms clean_box
#print axioms clean_of_flag

end

end ThreeCubesResearch.Sieve
