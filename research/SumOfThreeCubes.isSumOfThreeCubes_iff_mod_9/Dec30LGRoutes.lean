import Dec30LGJoin

/-! On each crossing, projections from a small multiple agree with projections at a multiple of a high power of three. -/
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


theorem Net.projection (r : Net Y h k j) (a : Plane T b Y N) (s : Row n T)
    (l : Land (k+k) j (good T b h) X₀) (e : Land (k+k) j (good T b h) Y₀)
    (d : Near X₀ Y₀) (v : dot N V=0) :
    dot V (T (place b h X₀))=dot V (T (place b h Y₀)) := by
  obtain ⟨U,W,u,w,f,c⟩ := l.2
  have p := r.pos X₀
  have q := r.pos Y₀
  have t := r.bound l.1
  have o {Z : Vec} := neighbor (V:=Z) s (mul_pos a.base p) (mul_pos a.base q) (right_dvd d b h)
    (right_dvd d.rev b h) (a.save p t) (a.save q (r.bound e.1)) u
  have z : (100:ℤ) ≤ (Y:ℤ)^3 :=
    (show (100:ℤ) ≤ Y by have := r.yp;omega).trans
      (le_self_pow₀ (by have := r.yp;omega) (by decide))
  have k := a.within _ p t U u W w (f.trans
    (mul_le_mul_of_nonneg_right z (sz_nonneg U)))
  exact two_tests a.nz c (a.first p t u) k v
    (o u.onLine (le_mul_of_one_le_left (sz_nonneg _) (by decide))) (o w f)

structure Route (T : ℕ → Vec) (N : Vec) (b Y H h m q : ℕ) : Prop where
  pos : 0 < m
  low : m ≤ Y^11
  div : h ∣ m
  high : 0 < q
  mult : b*H ∣ q
  proj : ∀ V, dot N V=0 → dot V (T (b*m))=dot V (T q)

theorem Net.route (r : Net Y h k j) (a : Plane T b Y N) (s : Row n T)
    (o : HasOdd (T 2)) : ∃ m q, Route T N b Y (3^j) h m q := by
  obtain ⟨y,ey,ly,x,lx,ex,w⟩ := r.path a s o
  refine ⟨weight h x,place b h y,r.pos x,r.base lx.1 ex,?_,mul_pos a.base (r.pos y),?_,?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · unfold place weight
    rw [ey]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  intro V v
  exact w (fun z => dot V (T (b*weight h x))=dot V (T (place b h z))) rfl
    (fun u z hu hz d e => e.trans (r.projection a s hu hz d v))

#print axioms Net.projection
#print axioms Net.route

end
end ThreeCubesResearch.LG
