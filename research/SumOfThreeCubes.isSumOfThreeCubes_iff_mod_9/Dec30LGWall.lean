import Dec30LGNet

/-! The right edge has the required parity property, and the middle admits no long gap. -/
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

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


open Axes
variable {X₀ Y₀ : Site}


theorem below_corner (b h : ℕ) (u : Inside (k+k) j X₀) :
    place b h X₀ ∣ place b h (k+k,j) :=
  Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ u.1)) (pow_dvd_pow _ u.2))

theorem wall_at (b h k t : ℕ) :
    (place b h (k+k,t):ℤ) = b*h*(3:ℤ)^t*2^k*2^k := by
  simp only [place,weight,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem Net.clear (r : Net Y h k j) (a : Plane T b Y N) (s : Row n T)
    (o : HasOdd (T 2)) (l : t ≤ j) :
    Clear N (Grad (T (place b h (k+k,j)))) (b*h*(3:ℤ)^t*2^k) k := by
  have bp := a.base
  have hp := r.hp
  have u : 0 < place b h (k+k,j) := mul_pos bp (r.pos _)
  have e : 2 ∣ place b h (k+k,j) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow_self 2 (show k+k ≠ 0 by have := r.kpos;omega)) _) _) _
  refine ⟨by positivity,a.odd,at_top s u e o,?_⟩
  have m := (r.two (le_refl _)).trans
    (Nat.pow_le_pow_right a.yp (by decide : 11 ≤ 34))
  have d := a.live3 s (by positivity) m t
  rw [mul_assoc b] at d
  have z := d.top s u (below_corner b h (show Inside (k+k) j (k+k,t) from ⟨le_rfl,l⟩))
  rw [←wall_at]
  exact z

theorem Net.no_mid (r : Net Y h k j) (a : Plane T b Y N) (s : Row n T) (l : t ≤ j) :
    ¬ LongGap N (Grad (T (place b h (k+k,j)))) (b*h*(3:ℤ)^t) k := by
  apply a.no_long s (r.pos (k,t)) (r.middle l) (mul_pos a.base (r.pos _))
    (below_corner b h ⟨by dsimp;omega,l⟩) _ r.left
  simp only [weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

#print axioms Net.clear
#print axioms Net.no_mid

end
end ThreeCubesResearch.LG
