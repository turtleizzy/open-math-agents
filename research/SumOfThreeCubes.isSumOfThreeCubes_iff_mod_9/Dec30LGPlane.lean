import Dec30LGStage

/-! A single integral plane contains all the short directions in the smaller window. -/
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

theorem three_line (a : On T b U) (c : On T b W) (d : On T b V)
    (f : 6*sz U*sz W*sz V < (b:ℤ)^2) : det U W V=0 := by
  obtain ⟨x,u⟩ := a.2
  obtain ⟨y,w⟩ := c.2
  obtain ⟨z,v⟩ := d.2
  by_contra n
  exact f.not_ge (FX.Rigid.triple_low (P:=Grad (T b)) (a:=x) (b:=y) (c:=z)
    (q:=b) u w v n)

theorem triple_limit (c : 601 ≤ Y) (u : 0 < sz U)
    (d : (Y:ℤ)^64*sz U^3 ≤ (b:ℤ)^2)
    (w : sz W ≤ (Y:ℤ)^3*sz U) (v : sz V ≤ (Y:ℤ)^58*sz U) :
    6*sz U*sz W*sz V < (b:ℤ)^2 := by
  have s : (6:ℤ) < Y := by omega
  have p : (1:ℤ) ≤ Y := by omega
  apply lt_of_lt_of_le _ d
  calc
    _ ≤ 6*sz U*((Y:ℤ)^3*sz U)*((Y:ℤ)^58*sz U) := by
      have := sz_nonneg W
      have := sz_nonneg V
      gcongr
    _ < (Y:ℤ)*sz U*((Y:ℤ)^3*sz U)*((Y:ℤ)^58*sz U) := by
      have : (0:ℤ) < Y := by omega
      gcongr
    _ = (Y:ℤ)^62*sz U^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p (by decide)) (by positivity)

structure Plane (T : ℕ → Vec) (b Y : ℕ) (N : Vec) : Prop extends Stage T b Y where
  odd : HasOdd N
  miss : ¬Output T b Y (Y^55)
  within : ∀ m : ℕ, 0 < m → m ≤ Y^55 → ∀ U, Least T (b*m) U →
    ∀ W, On T (b*m) W → sz W ≤ (Y:ℤ)^3*sz U → dot N W=0

theorem Stage.plane (a : Stage T b Y) (s : Row n T) (z : ¬Output T b Y (Y^55)) :
    ∃ N, Plane T b Y N := by
  obtain ⟨U,W,u,w,k,o⟩ := a.second s (m:=1) (by decide) (one_le_pow₀ a.yp) z
  rw [mul_one] at u w
  obtain ⟨N,y,h⟩ := odd_part o
  refine ⟨N,a,y,z,fun m p l X x V v f => ?_⟩
  apply h
  apply three_line u.onLine w (v.down s (dvd_mul_right _ _) (mul_pos a.base p))
  apply triple_limit a.low (sz_pos u.onLine.1) (a.short u) k
  have g := x.small _ (u.onLine.up s a.base p)
  rw [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)] at g
  apply f.trans
  rw [show (58:ℕ)=3+55 by decide,pow_add,mul_assoc]
  have e : (m:ℤ) ≤ (Y:ℤ)^55 := by exact_mod_cast l
  exact mul_le_mul_of_nonneg_left (g.trans
    (mul_le_mul_of_nonneg_right e (sz_nonneg _))) (by positivity)

theorem Plane.nz (a : Plane T b Y N) : N ≠ 0 := by
  obtain ⟨i,v⟩ := a.odd
  intro c
  apply v
  simp [c]

theorem Plane.first (a : Plane T b Y N) (p : 0 < m) (u : m ≤ Y^55)
    (v : Least T (b*m) V) : dot N V=0 :=
  a.within m p u V v V v.onLine (le_mul_of_one_le_left (sz_nonneg _)
    (one_le_pow₀ (by have h := a.yp;omega)))

#print axioms Stage.plane
#print axioms Plane.first

end
end ThreeCubesResearch.LG
