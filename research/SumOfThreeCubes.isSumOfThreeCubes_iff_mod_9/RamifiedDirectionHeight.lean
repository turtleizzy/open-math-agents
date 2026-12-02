import CubeDescentFamily
import Mathlib

/-! A discriminant-square test with a large prime power in the leading
cubic forces the direction to lie near the real Fermat boundary. -/
namespace ThreeCubesResearch.RamifiedDirectionHeight
open CubeDescentFamily

private theorem abs_le_of_dvd {h z : ℤ} (nz : z≠0) (dvd : h∣z) : |h|≤|z| := by
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr dvd)))

theorem factor_bound {q A B C S : ℤ} (pr : Prime q) (j : ℕ) (cn : C≠0) (an : A≠0)
    (divide : q^j∣C) (unit : ¬q∣6*B) (square : S^2=9*B^2-12*A*C) :
    |q^j|≤3*|B|+|S| := by
  have eq : (3*B-S)*(3*B+S)=12*A*C := by linear_combination -square
  have prod : q^j∣(3*B-S)*(3*B+S) := eq ▸ dvd_mul_of_dvd_right divide _
  have nz : (3*B-S)*(3*B+S)≠0 := eq ▸ mul_ne_zero (mul_ne_zero (by decide) an) cn
  have tri : |3*B-S|≤3*|B|+|S| := by
    have h := abs_sub_le (3*B) 0 S
    simpa only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤3)] using h
  by_cases left : q∣3*B-S
  · have right : ¬q∣3*B+S := fun d => unit (by
      have h := dvd_add left d
      rwa [show 3*B-S+(3*B+S)=6*B by ring] at h)
    exact (abs_le_of_dvd (left_ne_zero_of_mul nz) ((pr.coprime_iff_not_dvd.mpr right).pow_left.dvd_of_dvd_mul_right prod)).trans tri
  · have div := (pr.coprime_iff_not_dvd.mpr left).pow_left.dvd_of_dvd_mul_left prod
    apply (abs_le_of_dvd (right_ne_zero_of_mul nz) div).trans
    simpa only [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤3)] using abs_add_le (3*B) S

private theorem sum3 {a b c A : ℤ} (ha : |a|≤A) (hb : |b|≤A) (hc : |c|≤A) : |a+b+c|≤3*A := by
  have h := (abs_add_le (a+b) c).trans (add_le_add_left (abs_add_le a b) _)
  linarith

theorem polar_size {V P : Vector} {X M : ℤ} (height : ∀i,|V i|≤X) (source : ∀i,|P i|≤M) :
    |polar P V|≤3*M^2*X ∧ |polar V P|≤3*M*X^2 ∧ |total V|≤3*X^3 := by
  have one (i : Fin 3) : |P i^2*V i|≤M^2*X := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (source i) _) (height i) (abs_nonneg _) (sq_nonneg _)
  have two (i : Fin 3) : |V i^2*P i|≤M*X^2 := by
    rw [abs_mul,abs_pow,mul_comm M]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (height i) _) (source i) (abs_nonneg _) (sq_nonneg _)
  have three (i : Fin 3) : |V i^3|≤X^3 := by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (height i) _
  exact ⟨(sum3 (one 0) (one 1) (one 2)).trans_eq (by ring),
    (sum3 (two 0) (two 1) (two 2)).trans_eq (by ring),sum3 (three 0) (three 1) (three 2)⟩

theorem height {V P : Vector} {X M q S : ℤ} (pr : Prime q) (j : ℕ)
    (height : ∀i,|V i|≤X) (source : ∀i,|P i|≤M) (an : polar P V≠0) (cn : total V≠0)
    (divide : q^j∣total V) (unit : ¬q∣6*polar V P)
    (square : S^2=9*(polar V P)^2-12*polar P V*total V) : |q^j|≤23*M*X^2 := by
  obtain ⟨a,b,c⟩ := polar_size height source
  have mp := (abs_nonneg (P 0)).trans (source 0)
  have xp := (abs_nonneg (V 0)).trans (height 0)
  have sqb := pow_le_pow_left₀ (abs_nonneg _) b 2
  have ac := mul_le_mul a c (abs_nonneg _) (show 0≤3*M^2*X by positivity)
  have sprod : -(polar P V*total V)≤|polar P V| * |total V| := by rw [←abs_mul];exact neg_le_abs _
  have sc : |S|≤14*M*X^2 := by
    by_contra! gt
    have big := mul_self_lt_mul_self (show 0≤14*M*X^2 by positivity) gt
    have pos : 0≤M^2*X^4 := by positivity
    rw [sq_abs] at sqb
    rw [←sq (14*M*X^2),←sq |S|,sq_abs] at big
    nlinarith only [square,sqb,ac,sprod,pos,big]
  have lb := factor_bound pr j cn an divide unit square
  linarith

theorem compact {V P : Vector} {M K q S : ℤ} (pr : Prime q) (qp : 0<q)
    (box : ∀i,|V i|≤K*q) (source : ∀i,|P i|≤M) (an : polar P V≠0) (cn : total V≠0)
    (divide : q^3∣total V) (unit : ¬q∣6*polar V P)
    (square : S^2=9*(polar V P)^2-12*polar P V*total V) : q≤23*M*K^2 := by
  have h := height pr 3 box source an cn divide unit square
  rw [abs_of_pos (pow_pos qp 3)] at h
  apply le_of_mul_le_mul_right (a:=q^2) _ (pow_pos qp 2)
  nlinarith only [h]

#print axioms factor_bound
#print axioms height
#print axioms compact
end ThreeCubesResearch.RamifiedDirectionHeight
