import Dec30LGMatch

/-! A long gap in any of these slices contradicts the two independent short directions in the plane. -/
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


theorem Plane.no_gap (a : Plane T b Y N) (s : Row n T) (p : 0 < m) (l : m ≤ Y^55)
    (u : 0 < R₀) (e : b*m ∣ R₀)
    (f : SCrit.Gap (Slice N (Grad (T R₀)) ((b*m:ℕ):ℤ)) V x)
    (g : (Y:ℤ)^3 < x) : False := by
  obtain ⟨U,W,z,w,t,c⟩ := a.second s p l a.miss
  have v := (on_ray s u e).mpr ⟨f.ne,f.mem.1⟩
  have r := z.small _ v
  have y : 1 ≤ (Y:ℤ)^3 := one_le_pow₀ (by have := a.yp;omega)
  have lim : (Y:ℤ)^3*sz U < x*sz V :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left r (by omega))
      (mul_lt_mul_of_pos_right g (sz_pos f.ne))
  have k : ∀ X, On T (b*m) X → sz X ≤ (Y:ℤ)^3*sz U → cross X V=0 := by
    intro X j d
    apply swap_zero
    by_contra bad
    exact (d.trans_lt lim).not_ge (f.apart X
      ⟨((on_ray s u e).mp j).2,a.within _ p l U z X j d⟩ bad)
  exact c (parallel_trans (k U z.onLine (le_mul_of_one_le_left (sz_nonneg _) y))
    (k W w t) f.ne)

theorem Plane.no_long (a : Plane T b Y N) (s : Row n T)
    (p : 0 < m) (l : m ≤ Y^55) (u : 0 < R₀) (e : b*m ∣ R₀)
    (r : q₀*2^k = ((b*m:ℕ):ℤ)) (h : Y^4 ≤ 2^k) :
    ¬LongGap N (Grad (T R₀)) q₀ k := by
  rintro ⟨V,v⟩
  rw [r] at v
  apply a.no_gap s p l u e v
  have w : (Y:ℤ)^4 ≤ 2^k := by exact_mod_cast h
  have z := a.low
  apply lt_of_le_of_lt ((pow_le_pow_right₀ (by omega : (1:ℤ) ≤ Y)
    (by decide : 3 ≤ 4)).trans w)
  exact lt_mul_of_one_lt_right (by positivity) (by decide)

#print axioms Plane.no_long

end
end ThreeCubesResearch.LG
