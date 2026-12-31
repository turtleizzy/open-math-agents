import Dec30LGLeast

/-! The charge of a shortest direction stays constant on doubling. An isolated line gives long constant paths. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


theorem Least.down (a : Least T b V) (w : Row n T) (p : 0 < q) (d : b ∣ q)
    (f : Gain T q) : 72*sz V*sz (T q) < (q:ℤ)^2 := by
  obtain ⟨U,e,g⟩ := f
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.small _ (e.down w d p)) (by decide)) (sz_nonneg _)) g

theorem Least.step (a : Least T b V) (w : Row n T) (p : 0 < b)
    (f : Gain T b) (g : Gain T (b*2)) : dot V (T (b*2)) = dot V (T b) := by
  have h := a.down w (by positivity) (dvd_mul_right _ _) g
  have k := a.gain f
  push_cast at h
  apply Seven.freeze w p (by decide : 0 < (2:ℕ)) a.onLine.2
    (le_max_left _ (sz (T (b*2)))) (le_max_right _ _)
  rcases le_total (sz (T b)) (sz (T (b*2))) with u|u
  · rw [max_eq_right u]
    linarith only [h]
  rw [max_eq_left u]
  linarith only [k,sq_nonneg (b:ℤ)]

theorem same_line (nz : W ≠ 0) (c : cross V W=0) (e : dot W X = dot W Z) :
    dot V X=dot V Z := by
  obtain ⟨i,u⟩ := exists_coord nz
  have h : W i • V=V i • W := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination -cross_coord c i j
  apply mul_left_cancel₀ u
  rw [←SCrit.dot_sc,h,SCrit.dot_sc,e,←SCrit.dot_sc,←h,SCrit.dot_sc]

theorem Alone.step (a : Alone T b V L) (v : On T b V) (w : Row n T) (p : 0 < b)
    (g : 0 < t) (u : t ≤ L) (f : Gain T (b*t)) (h : Gain T (b*(t*2))) :
    dot V (T (b*(t*2)))=dot V (T (b*t)) := by
  rw [←mul_assoc] at h ⊢
  have x := v.up w p g
  obtain ⟨W,m⟩ := x.least
  apply same_line m.onLine.1 _ (m.step w (by positivity) f h)
  apply a W (m.onLine.down w (dvd_mul_right _ _) (by positivity))
  apply (m.small _ x).trans
  rw [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (sz_nonneg _)

def Window (T : ℕ → Vec) (b L : ℕ) :=
  ∀ t : ℕ, 0 < t → t ≤ L → Gain T (b*t)

theorem Alone.chain (a : Alone T b V L) (v : On T b V) (w : Row n T) (p : 0 < b)
    (f : Window T b L) (g : 0 < t) (u : t*2^j ≤ L) :
    dot V (T (b*(t*2^j)))=dot V (T (b*t)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc t] at u ⊢
    have e : t*2^j ≤ L := by omega
    exact (a.step v w p (by positivity) e (f _ (by positivity) e)
      (f _ (by positivity) u)).trans (ih e)

#print axioms Least.step
#print axioms Alone.chain

end
end ThreeCubesResearch.LG
