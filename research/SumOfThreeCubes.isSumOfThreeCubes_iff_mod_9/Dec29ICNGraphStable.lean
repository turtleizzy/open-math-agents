import Mathlib

/-! Consecutive interpolation ratios agree along enough sample directions. -/
namespace ThreeCubesResearch.ICN.Graph

open Polynomial

theorem label_eq {G k H l S B : ℤ}
    (g : B ∣ k-S*G) (h : B ∣ l-S*H) (small : |k| * |H|+|l| * |G| < B) :
    k*H = l*G := by
  have d : B ∣ k*H-l*G := by
    rw [show k*H-l*G = (k-S*G)*H-(l-S*H)*G by ring]
    exact dvd_sub (dvd_mul_of_dvd_left g _) (dvd_mul_of_dvd_left h _)
  by_contra ne
  have a := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs _ _).mpr d)
  have b := abs_sub (k*H) (l*G)
  rw [abs_mul,abs_mul] at b
  exact (not_lt_of_ge (a.trans b)) small

theorem transfer {ι : Type} [Fintype ι] {f : ι → ℤ}
    {P Q R T : ℤ[X]} (inj : Function.Injective f)
    (card : max (P.natDegree + T.natDegree) (R.natDegree + Q.natDegree) < Fintype.card ι)
    {G k H l S : ι → ℤ} {B : ℤ}
    (g : ∀ i, B ∣ k i-S i*G i) (h : ∀ i, B ∣ l i-S i*H i)
    (small : ∀ i, |k i| * |H i|+|l i| * |G i| < B)
    (nz : ∀ i, G i*H i ≠ 0)
    (old : ∀ i, G i*P.eval (f i) = k i*Q.eval (f i))
    (new : ∀ i, H i*R.eval (f i) = l i*T.eval (f i)) : P*T = R*Q := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
  · intro i
    rw [eval_mul,eval_mul]
    apply mul_left_cancel₀ (nz i)
    have u := label_eq (g i) (h i) (small i)
    linear_combination
      H i * T.eval (f i) * old i - G i * Q.eval (f i) * new i +
        Q.eval (f i) * T.eval (f i) * u
  · exact lt_of_le_of_lt (max_le_max natDegree_mul_le natDegree_mul_le) card

#print axioms label_eq
#print axioms transfer

end ThreeCubesResearch.ICN.Graph
