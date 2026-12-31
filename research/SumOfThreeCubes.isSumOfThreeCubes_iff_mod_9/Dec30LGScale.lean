import Dec30LGDepth

/-! After failure of the odd-scalar test, shortest vectors double and their unscaled charges remain constant. -/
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

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

theorem Stage.pick (a : Stage T b Y) (p : 0 < m) (e : m ≤ Y^55) :
    ∃ V, Least T (b*m) V := by
  obtain ⟨_,v,_⟩ := a.save p e
  exact v.least

theorem Stage.gain (a : Stage T b Y) (p : 0 < m) (e : m ≤ Y^55) :
    Gain T (b*m) := (a.save p e).weaken (by decide)

theorem Plane.double (a : Plane T b Y N) (s : Row n T) (r : 0 < m)
    (l : m*2 ≤ Y^55) (z : ¬ Alive T (b*m) N) (v : Least T (b*m) V) :
    Least T (b*(m*2)) ((2:ℤ) • V) := by
  have k := mul_pos a.base r
  obtain ⟨W,w⟩ := a.pick (by positivity) l
  have f := a.first (by positivity) l w
  rw [←mul_assoc] at w ⊢
  have u : ¬ Alive T (b*m*2) N := fun y => z (y.down s (by positivity) (dvd_mul_right _ _))
  obtain ⟨U,t,e⟩ := half u w.onLine f s k
  refine ⟨by simpa using v.onLine.up s k (by decide : 0 < (2:ℕ)),fun Z h => ?_⟩
  apply le_trans _ (w.small _ h)
  rw [e,sc_sz,sc_sz]
  exact mul_le_mul_of_nonneg_left (v.small _ t) (abs_nonneg _)

theorem Plane.keep (a : Plane T b Y N) (s : Row n T) (r : 0 < m)
    (z : ¬ Alive T (b*m) N) (v : Least T (b*m) V) (l : m*2^j ≤ Y^55) :
    Least T (b*(m*2^j)) (((2:ℤ)^j) • V) ∧
      dot V (T (b*(m*2^j)))=dot V (T (b*m)) := by
  induction j with
  | zero => simpa using v
  | succ j ih =>
    rw [pow_succ,←mul_assoc] at l
    have y : m*2^j ≤ Y^55 := by omega
    obtain ⟨w,e⟩ := ih y
    have t := mul_pos r (pow_pos (by decide : 0 < (2:ℕ)) j)
    have p := mul_pos a.base t
    have g : ¬ Alive T (b*(m*2^j)) N := fun h =>
      z (h.down s p (Nat.mul_dvd_mul_left b (dvd_mul_right _ _)))
    rw [pow_succ,←mul_assoc m,pow_succ' (2:ℤ),mul_smul]
    refine ⟨a.double s t l g w,?_⟩
    have f := a.gain (by positivity) l
    rw [←mul_assoc b] at f ⊢
    have h := w.step s p (a.gain t y) f
    rw [SCrit.dot_sc,SCrit.dot_sc] at h
    exact (mul_left_cancel₀ (by positivity) h).trans e

#print axioms Plane.double
#print axioms Plane.keep

end
end ThreeCubesResearch.LG
