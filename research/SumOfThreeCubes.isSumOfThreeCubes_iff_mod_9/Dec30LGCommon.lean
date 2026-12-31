import Dec30LGPath

/-! Divisibility of charge differences on two unrelated multiples of a common modulus. -/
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


theorem On.dot_dvd (u : On T d V) (s : Row n T) (p : 0 < q) (l : d ∣ q) :
    (d:ℤ)^2 ∣ 3*(dot V (T d)-dot V (T q)) := by
  have e := Nat.pos_of_dvd_of_pos l p
  exact Seven.dot_diff u.2 (s.compatible d q e p l) (s.precise d e)
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr l) 2).trans (s.precise q p))

theorem On.pair_dvd (u : On T d V) (s : Row n T)
    (p : 0 < q) (l : d ∣ q) (f : 0 < m) (e : d ∣ m) :
    (d:ℤ)^2 ∣ 3*(dot V (T q)-dot V (T m)) := by
  have h := dvd_sub (u.dot_dvd s f e) (u.dot_dvd s p l)
  rwa [←mul_sub,sub_sub_sub_cancel_left] at h

theorem On.pair_up {H₀ : ℕ} (u : On T d V) (s : Row n T) (f : 0 < d) (h : 0 < H₀)
    (p : 0 < q) (l : d*H₀ ∣ q) (g : 0 < m) (e : d*H₀ ∣ m) :
    (d:ℤ)^2*H₀ ∣ 3*(dot V (T q)-dot V (T m)) := by
  have w := (u.up s f h).pair_dvd s p l g e
  rw [Nat.cast_mul,SCrit.dot_sc,SCrit.dot_sc] at w
  apply (mul_dvd_mul_iff_left (by positivity : (H₀:ℤ) ≠ 0)).mp
  rw [show (H₀:ℤ)*((d:ℤ)^2*H₀)=((d:ℤ)*H₀)^2 by ring,
    show (H₀:ℤ)*(3*(dot V (T q)-dot V (T m))) =
      3*((H₀:ℤ)*dot V (T q)-H₀*dot V (T m)) by ring]
  exact w

theorem six_low (p : 0 < m) (l : q ∣ m*6) :
    (q:ℤ)^2 ≤ 36*(q.gcd m:ℤ)^2 := by
  have z : q ∣ q.gcd m*6 := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) l
  have e : q ≤ q.gcd m*6 := Nat.le_of_dvd
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right q p) (by decide)) z
  have u : (q:ℤ) ≤ (q.gcd m:ℤ)*6 := by exact_mod_cast e
  have v := pow_le_pow_left₀ (Int.natCast_nonneg _) u 2
  linarith only [v]

theorem Least.saving (u : Least T q V) (e : Saving C T q) (k : 0 ≤ C) :
    C*sz V*sz (T q) < (q:ℤ)^2 := by
  obtain ⟨W,w,d⟩ := e
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (u.small _ w) k) (sz_nonneg _)) d

#print axioms On.pair_up
#print axioms six_low

end
end ThreeCubesResearch.LG
