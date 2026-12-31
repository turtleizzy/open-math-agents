import Dec30LGValues

/-! When a second independent direction appears, a short relation determines the residue at the input factor. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

theorem Persist.separate (a : Persist T b J m U) (c : Persist T b J (m*h) W)
    (d : Persist T b J 1 V) (s : Row n T) (p : 0 < b) (j : 0 < J)
    (hh : 0 < h) (k : 600*m^3*h^2 < J) (z : N ≠ 0)
    (u : dot N U=0) (v : dot N V=0) (w0 : dot N W=0) (l : cross U W ≠ 0) :
    ∃ r : ℤ, r≠0 ∧ |r| ≤ 200*(h:ℤ) ∧ (m:ℤ) ∣ 3*r*(dot V (T b)-dot V (T (b*m))) := by
  have o := a.pos
  have r := c.base
  rw [←mul_assoc] at r
  have m0 := mul_pos p o
  have y : sz W ≤ (h:ℤ)*sz U := by
    simpa only [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)] using
      r.small _ (a.base.onLine.up s m0 hh)
  have t := d.base
  rw [mul_one] at t
  have u' := t.small _ (a.at_base s p)
  have bV : dot N ((m:ℤ) • V)=0 := by
    simp [dot] at v ⊢
    linear_combination (m:ℤ)*v
  have bZ : sz ((m:ℤ) • V) ≤ (m:ℤ)*sz U := by
    rw [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left u' (Int.natCast_nonneg _)
  obtain ⟨x,y',w,ne,e,j',k',f⟩ := a.base.relation z
    (show (1:ℤ) ≤ h by exact_mod_cast hh) (show (1:ℤ) ≤ m by exact_mod_cast o)
    u w0 bV y bZ (r.onLine.down s (dvd_mul_right _ _) (mul_pos m0 hh))
    (t.onLine.up s p o)
  refine ⟨w,?_,k',linked_values s p j a c d f (scale_cost o hh e j' k' k)⟩
  intro o'
  rw [o',zero_smul] at f
  obtain ⟨a0,b0⟩ := independent l f
  exact ne.elim (fun g => g a0) (fun g => g.elim (fun i => i b0) (fun t => t o'))

#print axioms Persist.separate

end
end ThreeCubesResearch.LG
