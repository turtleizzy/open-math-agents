import Dec30LGRoutes

/-! A fixed saving in a short window recovers a simultaneous residue of one shortest direction, in the odd case. -/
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


variable {H₀ : ℕ}

theorem Route.small (e : Route T N b Y H₀ h m q) (a : Stage T b Y) :
    m ≤ Y^55 := e.low.trans (Nat.pow_le_pow_right a.yp (by decide))

theorem Route.bounded (e : Route T N b Y H₀ h m q) (a : Stage T b Y) (s : Row n T)
    (v : Least T (b*t) V) (p : 0 < t) (l : t ≤ Y^11) (u : Y^40 ≤ H₀) :
    18*sz V*sz (T (b*m)) < (b:ℤ)^2*H₀ := by
  obtain ⟨W,w,g⟩ := a.gain e.pos (e.small a)
  have r := v.between w s a.base p e.pos
  have d : t*m^2 ≤ H₀ := calc
    _ ≤ Y^11*(Y^11)^2 := Nat.mul_le_mul l (Nat.pow_le_pow_left e.low _)
    _ = Y^33 := by ring
    _ ≤ Y^40 := Nat.pow_le_pow_right a.yp (by decide)
    _ ≤ _ := u
  have f : (t:ℤ)*m^2 ≤ H₀ := by exact_mod_cast d
  have y := mul_le_mul_of_nonneg_right r (sz_nonneg (T (b*m)))
  rw [Nat.cast_mul] at g
  have z := mul_lt_mul_of_pos_left g (by exact_mod_cast p : (0:ℤ) < t)
  linarith only [z,y,mul_le_mul_of_nonneg_left f (sq_nonneg (b:ℤ)),
    mul_nonneg (sz_nonneg V) (sz_nonneg (T (b*m)))]

theorem Route.align (e : Route T N b Y H₀ h m q) (f : Route T N b Y H₀ g t d)
    (a : Stage T b Y) (s : Row n T) (v : Least T (b*m) V)
    (r : dot N V=0) (u : Y^40 ≤ H₀) : dot V (T (b*m))=dot V (T (b*t)) := by
  have z := v.onLine.down s (dvd_mul_right _ _) (mul_pos a.base e.pos)
  have y : 0 < H₀ := Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans e.mult) e.high
  apply fit _ (e.bounded a s v e.pos e.low u) (f.bounded a s v e.pos e.low u)
  rw [e.proj V r,f.proj V r]
  exact z.pair_up s a.base y e.high e.mult f.high f.mult

theorem Stage.output (a : Stage T b Y) (s : Row n T) (o : HasOdd (T 2)) :
    Output T b Y (Y^55) := by
  by_contra z
  obtain ⟨N,u⟩ := a.plane s z
  obtain ⟨k,j,r⟩ := net a.low (by decide : 0 < (1:ℕ)) a.yp
  obtain ⟨m,q,e⟩ := r.route u s o
  obtain ⟨V,v⟩ := a.pick e.pos (e.small a)
  have c := u.first e.pos (e.small a) v
  apply z
  refine ⟨m,e.pos,e.small a,V,v,fun h p l => ?_⟩
  have t : Net Y h k j := ⟨a.low,p,l,r.left,r.right,r.front,r.back⟩
  obtain ⟨d,j',f⟩ := t.route u s o
  rw [e.align f a s v c r.front]
  exact dot_change s V (f.div.trans (dvd_mul_left _ _)) (mul_pos a.base f.pos)

#print axioms Route.align
#print axioms Stage.output

end
end ThreeCubesResearch.LG
