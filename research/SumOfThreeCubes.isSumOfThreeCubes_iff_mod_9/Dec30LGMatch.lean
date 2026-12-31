import Dec30LGEnds

/-! Compare all the line conditions at divisors of a common modulus using one gradient. -/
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


theorem on_ray (s : Row n T) (p : 0 < R₀) (e : q ∣ R₀) :
    On T q V ↔ V ≠ 0 ∧ SCrit.Ray (Grad (T R₀)) (q:ℤ) V := by
  have g : FX.Mesh.congr q (T R₀) (T q) :=
    s.compatible q R₀ (Nat.pos_of_dvd_of_pos e p) p e
  rw [SCrit.ray_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun i => ?_⟩
    change (q:ℤ) ∣ V i-c*T R₀ i^2
    rw [show V i-c*T R₀ i^2=V i-c*T q i^2-c*(T R₀ i^2-T q i^2) by ring]
    exact dvd_sub (h i) (dvd_mul_of_dvd_right (g.grad i) _)
  rintro ⟨c,h⟩
  refine ⟨c,fun i => ?_⟩
  rw [show V i-c*T q i^2=V i-c*T R₀ i^2+c*(T R₀ i^2-T q i^2) by ring]
  exact dvd_add (h i) (dvd_mul_of_dvd_right (g.grad i) _)

theorem at_top (s : Row n T) (p : 0 < R₀) (d : 2 ∣ R₀) (o : HasOdd (T 2)) :
    HasOdd (Grad (T R₀)) := by
  obtain ⟨i,r⟩ := o
  refine ⟨i,fun u => r ?_⟩
  have f := s.compatible 2 R₀ (by decide) p d i
  norm_num at f
  have x : (2:ℤ) ∣ T R₀ i :=
    Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ T R₀ i^2 from u)
  simpa only [sub_sub_cancel] using dvd_sub x f

theorem Alive.top (a : Alive T q N) (s : Row n T) (p : 0 < R₀) (e : q ∣ R₀) :
    ∃ c : ℤ, ¬2 ∣ c ∧ (q:ℤ) ∣ c*dot N (Grad (T R₀)) := by
  obtain ⟨c,w,d⟩ := a
  refine ⟨c,w,?_⟩
  change (q:ℤ) ∣ c*polar N (T R₀)
  rw [show c*polar N (T R₀) =
    c*(polar N (T R₀)-polar N (T q))+c*polar N (T q) by ring]
  exact dvd_add (dvd_mul_of_dvd_right (change_polar s p e N) _) d

def Balanced (T : ℕ → Vec) (q : ℕ) :=
  ∃ U W : Vec, Least T q U ∧ On T q W ∧ sz W ≤ 100*sz U ∧ cross U W ≠ 0

theorem Plane.unbalanced (a : Plane T b Y N) (s : Row n T)
    (p : 0 < m) (l : m ≤ Y^55) (u : 0 < R₀) (e : b*m ∣ R₀)
    (f : ¬ Balanced T (b*m)) (v : Least T (b*m) V) :
    SCrit.Gap (Slice N (Grad (T R₀)) ((b*m:ℕ):ℤ)) V 100 := by
  refine ⟨⟨⟨((on_ray s u e).mp v.onLine).2,a.first p l v⟩,v.onLine.1,fun W w ne =>
    v.small W ((on_ray s u e).mpr ⟨ne,w.1⟩)⟩,fun W w c => ?_⟩
  have nw : W ≠ 0 := fun h => c (swap_zero (by rw [h,cross_zero]))
  exact le_of_not_gt (fun z => f ⟨V,W,v,(on_ray s u e).mpr ⟨nw,w.1⟩,z.le,c⟩)

#print axioms Plane.unbalanced
#print axioms Alive.top

end
end ThreeCubesResearch.LG
