import Dec30HAPortGap

/-! One of the forward reading or a transverse reading works uniformly for the complete slice. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


theorem projected (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (eq : cube A=n*D^3)
    (top : ((Q*Q:ℕ):ℤ) ∣ cube U-n) (u : IsCoprime ((Q*Q:ℕ):ℤ) (A l))
    (d : ((Q*Q:ℕ):ℤ) ∣ D^k) (c : cost A l < (Q:ℤ)) :
    ∃ f, Projected D A U Q (cost A l) f := by
  have p : 0 < Q := by have := cost_pos A l;omega
  have w := cost_ge A l
  by_cases a : ((Q*Q:ℕ):ℤ) ∣ polar (offset D A U) A
  · obtain ⟨x,y,e,r,s,h⟩ := Axes.pigeon Q p (component A U l (l+1)) (component A U l (l+2))
    have g : Aligned A U l (Q*Q) x y := h
    have nz := coeff_ne nc dn eq l
    have b := reading_nonzero eq top a u d nz g e r s (Nat.sqrt_eq _).symm
      (w.2.2.2.trans_lt c)
    refine ⟨transverse l x y,b,?_,fun V => projected_gap eq top a u d nz g r s rfl p⟩
    intro V
    exact (reading_size l r s V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w.1 (by positivity)) (sz_nonneg _))
  refine ⟨direct A,a,?_,fun _ v _ ne => (ne v).elim⟩
  intro V
  have v := polar_size A V
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at v
  have t : 1 ≤ (Q:ℤ) := by omega
  have cap := w.2.1.trans (le_mul_of_one_le_right (cost_pos A l).le t)
  change |polar V A| ≤ _
  exact (show |polar V A| ≤ 3*|polar V A| by linarith [abs_nonneg (polar V A)]).trans
    (v.trans (mul_le_mul_of_nonneg_right cap (sz_nonneg _)))

theorem lin_div {f : Vec →ₗ[ℤ] ℤ} (h : ∀ i, z ∣ V i) : z ∣ f V := by
  choose w t using h
  have e : V=z • (w : Vec) := funext t
  rw [e,map_smul,smul_eq_mul]
  exact dvd_mul_right _ _

theorem lin_gap {f : Vec →ₗ[ℤ] ℤ} (v : f (offset D A X) ≠ f (offset D A Y))
    (e : (q:ℤ) • V = Y-X) : f V ≠ 0 := by
  intro z
  apply v
  rw [←sub_eq_zero,←map_sub,show offset D A X - offset D A Y = D • ((q:ℤ) • V) by
    rw [e,smul_sub];unfold offset;abel]
  rw [map_smul,map_smul,z,smul_zero,smul_zero]

#print axioms projected
#print axioms lin_gap


end Port

end
end ThreeCubesResearch.HA
