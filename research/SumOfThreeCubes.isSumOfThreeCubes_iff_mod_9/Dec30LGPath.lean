import Dec30LGApart

/-! There is a path of balanced sites from the bottom to the top of the array. -/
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


def good (T : ℕ → Vec) (b h : ℕ) (x : Site) := Balanced T (place b h x)

theorem Net.path (r : Net Y h k j) (a : Plane T b Y N) (s : Row n T)
    (o : HasOdd (T 2)) : ∃ y, y.2=j ∧ FromBase (k+k) j (good T b h) y := by
  let S (x : Site) := ∃ w : Site, Inside (k+k) j w ∧ w.1=0 ∧ ¬good T b h w ∧
    ∃ V U : Vec, Least T (place b h w) V ∧ Least T (place b h x) U ∧ cross V U=0
  apply crossing (S:=S)
  · intro x hx z f
    obtain ⟨V,v⟩ := a.pick (r.pos x) (r.bound hx)
    exact ⟨x,hx,f,z,V,V,v,v,cross_id V⟩
  · rintro y hy t e ⟨x,hx,d,z,V,W,v,w,c⟩
    exact r.apart a s o hx hy d e z t v w c
  rintro x y _ hy z _ d ⟨w,hw,t,e,V,U,v,u,c⟩
  obtain ⟨W,g⟩ := a.pick (r.pos y) (r.bound hy)
  have p := parallel_six s (mul_pos a.base (r.pos x)) (mul_pos a.base (r.pos y))
    (right_dvd d b h) (right_dvd d.rev b h) z u g
  exact ⟨w,hw,t,e,V,W,v,g,parallel_trans c (swap_zero p) u.onLine.1⟩

#print axioms Net.path

end
end ThreeCubesResearch.LG
