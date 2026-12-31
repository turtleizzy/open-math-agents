import Dec30LGWall

/-! Adjacent unbalanced sites have parallel shortest vectors. Opposite walls cannot have one in common. -/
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


theorem Net.apart (r : Net Y h k j) (a : Plane T b Y N) (s : Row n T)
    (o : HasOdd (T 2)) (l : Inside (k+k) j X₀) (f : Inside (k+k) j Y₀)
    (d : X₀.1=0) (e : Y₀.1=k+k)
    (x0 : ¬Balanced T (place b h X₀)) (y0 : ¬Balanced T (place b h Y₀))
    (v : Least T (place b h X₀) V) (w : Least T (place b h Y₀) W) :
    cross V W ≠ 0 := by
  have p := mul_pos a.base (r.pos (k+k,j))
  have g := a.unbalanced s (r.pos X₀) (r.bound l) p (below_corner b h l) x0 v
  have u := a.unbalanced s (r.pos Y₀) (r.bound f) p (below_corner b h f) y0 w
  rw [show ((b*weight h X₀:ℕ):ℤ) = b*h*(3:ℤ)^X₀.2 by simp [weight,d,mul_assoc]] at g
  rw [show ((b*weight h Y₀:ℕ):ℤ) = b*h*(3:ℤ)^Y₀.2*2^k*2^k by
    rw [←wall_at];simp [place,weight,e]] at u
  have bp := a.base
  have hp := r.hp
  have z : ¬(2:ℤ) ∣ 3^X₀.2 := fun t => (by decide : ¬(2:ℤ) ∣ 3)
    (Int.prime_two.dvd_of_dvd_pow t)
  intro eq
  exact (endpoints (by positivity) z r.kpos (r.clear a s o f.2) g u eq).elim
    (r.no_mid a s l.2) (r.no_mid a s f.2)

theorem On.six (a : On T q V) (s : Row n T) (p : 0 < q) (e : m ∣ q*6) :
    On T m ((6:ℤ) • V) := by
  simpa using (a.up s p (by decide : 0 < (6:ℕ))).down s e (by positivity)

theorem Least.six (v : Least T q V) (s : Row n T) (p : 0 < m) (d : q ∣ m*6)
    (w : On T m W) : sz V ≤ 6*sz W := by
  simpa only [sc_sz,abs_of_pos (by decide : (0:ℤ) < 6)]
    using v.small _ (w.six s p d)

theorem parallel_six (s : Row n T) (p : 0 < q) (u : 0 < m)
    (d : q ∣ m*6) (e : m ∣ q*6) (z : ¬Balanced T q)
    (v : Least T q V) (w : Least T m W) : cross V W=0 := by
  have c : cross V ((6:ℤ) • W)=0 := by
    by_contra k
    apply z
    refine ⟨V,_,v,w.onLine.six s u d,?_,k⟩
    rw [sc_sz,abs_of_pos (by decide : (0:ℤ) < 6)]
    linarith only [w.six s p e v.onLine,sz_nonneg V]
  funext i
  have r := congrFun c i
  fin_cases i <;> simp [cross] at r ⊢ <;> linarith

#print axioms Net.apart
#print axioms parallel_six

end
end ThreeCubesResearch.LG
