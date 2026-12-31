import Dec30LGCommon

/-! A charge cannot change in a step of the array when its vector is short at one end. -/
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


theorem fit (p : a ∣ 3*(dot V X-dot V Z)) (x : 18*sz V*sz X < a)
    (z : 18*sz V*sz Z < a) : dot V X=dot V Z := by
  by_contra w
  have d : a ≤ |3*(dot V X-dot V Z)| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) (sub_ne_zero.mpr w))) ((dvd_abs _ _).mpr p)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)] at d
  linarith only [Seven.dot_le V X,Seven.dot_le V Z,abs_sub (dot V X) (dot V Z),x,z,d]

theorem neighbor_bound (v : sz V ≤ 600*sz W)
    (g : 1000000*sz W*sz X < (q:ℤ)^2) (l : (q:ℤ)^2 ≤ 36*a) :
    18*sz V*sz X < a := by
  have h := mul_le_mul_of_nonneg_right v (sz_nonneg X)
  linarith only [g,l,h,mul_nonneg (sz_nonneg W) (sz_nonneg X)]

theorem neighbor (s : Row n T) (p : 0 < q) (u : 0 < m)
    (d : q ∣ m*6) (e : m ∣ q*6) (a : Saving 1000000 T q) (b : Saving 1000000 T m)
    (l : Least T q U) (v : On T q V) (f : sz V ≤ 100*sz U) :
    dot V (T q)=dot V (T m) := by
  obtain ⟨W,w,t⟩ := b
  have y := (v.down s (Nat.gcd_dvd_left q m) p).pair_dvd s
    p (Nat.gcd_dvd_left q m) u (Nat.gcd_dvd_right q m)
  apply fit y
  · exact neighbor_bound (by linarith only [f,sz_nonneg U])
      (l.saving a (by decide)) (six_low u d)
  have i := six_low p e
  rw [Nat.gcd_comm] at i
  exact neighbor_bound (by linarith only [l.six s u d w,f]) t i

theorem two_tests (nz : N ≠ 0) (g : cross U W ≠ 0)
    (u : dot N U=0) (w : dot N W=0) (v : dot N V=0)
    (e : dot U X=dot U Z) (f : dot W X=dot W Z) : dot V X=dot V Z := by
  obtain ⟨i,p⟩ := exists_coord nz
  have m := FX.Rigid.det_normal N U W V i
  rw [u,w,v,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at m
  obtain ⟨j,t⟩ := exists_coord g
  have z := decomposition ((mul_eq_zero.mp m).resolve_left p) j
  apply mul_left_cancel₀ t
  rw [←SCrit.dot_sc,z,SCrit.dot_add,SCrit.dot_sc,e,f,
    ←SCrit.dot_sc,←SCrit.dot_add,←z,SCrit.dot_sc]

#print axioms neighbor
#print axioms two_tests

end
end ThreeCubesResearch.LG
