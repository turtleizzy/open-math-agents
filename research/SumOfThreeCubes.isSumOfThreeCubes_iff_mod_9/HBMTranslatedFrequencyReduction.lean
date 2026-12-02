import HBMTranslatedRationalLargeSieve

/-! Canonical simultaneous reduction of the three frequencies in the squared
Fourier sum of (5.3). All rational frequencies are counted once for any given
admissible larger denominator. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedFrequencyReduction
open Finset HBMTranslatedFareyCluster HBMTranslatedRationalLargeSieve HBMTranslatedGridParseval

def common (w : Row) := w.1.gcd ((w.2 0).gcd ((w.2 1).gcd (w.2 2)))

def scale (h : ℕ) (w : Row) : Row := (h*w.1,fun i => h*w.2 i)

def reduce (w : Row) : Row := (w.1/common w,fun i => w.2 i/common w)

theorem scale_common (h : ℕ) (w : Row) : common (scale h w)=h*common w := by
  simp only [common,scale,Nat.gcd_mul_left]

private theorem common_den (w : Row) : common w∣w.1 := Nat.gcd_dvd_left ..

private theorem common_num (w : Row) (i : Fin 3) : common w∣w.2 i := by
  have h := Nat.gcd_dvd_right w.1 ((w.2 0).gcd ((w.2 1).gcd (w.2 2)))
  fin_cases i
  · exact h.trans (Nat.gcd_dvd_left ..)
  · exact h.trans ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
  · exact h.trans ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))

theorem common_pos {w : Row} (p : 0<w.1) : 0<common w := Nat.gcd_pos_of_pos_left _ p

theorem recover (w : Row) : scale (common w) (reduce w)=w := by
  apply Prod.ext (Nat.mul_div_cancel' (common_den w))
  funext i
  exact Nat.mul_div_cancel' (common_num w i)

theorem reduced {w : Row} (p : 0<w.1) : Reduced (reduce w) := by
  have eq := congrArg common (recover w)
  rw [scale_common] at eq
  change common (reduce w)=1
  exact Nat.eq_of_mul_eq_mul_left (common_pos p) (eq.trans (Nat.mul_one _).symm)

theorem reduced_pos {w : Row} (p : 0<w.1) : 0<(reduce w).1 := by
  have eq := congrArg Prod.fst (recover w)
  change common w*(reduce w).1=w.1 at eq
  by_contra! n
  rw [Nat.eq_zero_of_le_zero n,mul_zero] at eq
  omega

theorem reduced_lt {w : Row} (h : ∀ i,w.2 i<w.1) (i : Fin 3) :
    (reduce w).2 i<(reduce w).1 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=common w)
  exact (show (scale (common w) (reduce w)).2 i<(scale (common w) (reduce w)).1 from
    (recover w).symm ▸ h i)

theorem primitive_reduction {w : Row} (wr : Reduced w) {h : ℕ} (hp : 0<h) :
    reduce (scale h w)=w := by
  have c : common (scale h w)=h := by rw [scale_common,show common w=1 from wr,mul_one]
  apply Prod.ext
  · change h*w.1/common (scale h w)=w.1
    rw [c,Nat.mul_div_cancel_left _ hp]
  · funext i
    change h*w.2 i/common (scale h w)=w.2 i
    rw [c,Nat.mul_div_cancel_left _ hp]

theorem phase_reduce {S : ℕ} {w : Row} (p : 0<w.1) (x : Grid S 3) :
    phase w x=phase (reduce w) x := by
  have hp := common_pos p
  have c : (common w:ℝ)≠0 := by exact_mod_cast hp.ne'
  apply prod_congr rfl
  intro i _
  have num : (w.2 i:ℝ)=(common w:ℝ)*(reduce w).2 i := by
    exact_mod_cast (congrArg (fun z : Row => z.2 i) (recover w)).symm
  have den : (w.1:ℝ)=(common w:ℝ)*(reduce w).1 := by
    exact_mod_cast (congrArg Prod.fst (recover w)).symm
  rw [num,den,mul_div_mul_left _ _ c]

theorem den_dvd (w : Row) : (reduce w).1∣w.1 := by
  have eq := congrArg Prod.fst (recover w)
  change common w*(reduce w).1=w.1 at eq
  rw [←eq]
  exact dvd_mul_left ..

theorem unique_at_den {w v : Row} (wp : 0<w.1) (e : w.1=v.1)
    (r : reduce w=reduce v) : w=v := by
  have den : common w*(reduce w).1=common v*(reduce w).1 := by
    have a := congrArg Prod.fst (recover w)
    have b := congrArg Prod.fst (recover v)
    change common w*(reduce w).1=w.1 at a
    change common v*(reduce v).1=v.1 at b
    rw [←r] at b
    exact a.trans (e.trans b.symm)
  have g := Nat.eq_of_mul_eq_mul_right (reduced_pos wp) den
  exact (recover w).symm.trans ((congrArg₂ scale g r).trans (recover v))
#print axioms reduced
#print axioms phase_reduce
#print axioms unique_at_den
end ThreeCubesResearch.HBMTranslatedFrequencyReduction
