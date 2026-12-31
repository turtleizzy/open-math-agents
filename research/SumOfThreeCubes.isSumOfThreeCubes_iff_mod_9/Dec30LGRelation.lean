import Dec30LGBox

/-! An anisotropic pigeonhole bound on a relation in a plane of congruence directions. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

theorem line_combo (l : Seven.parallel q V X) (m : Seven.parallel q W X)
    (a c : ℤ) : Seven.parallel q (a • V+c • W) X := by
  obtain ⟨x,f⟩ := l
  obtain ⟨y,g⟩ := m
  refine ⟨a*x+c*y,fun i => ?_⟩
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show a*V i+c*W i-(a*x+c*y)*X i^2=a*(V i-x*X i^2)+c*(W i-y*X i^2) by ring]
  exact dvd_add (dvd_mul_of_dvd_right (f i) _) (dvd_mul_of_dvd_right (g i) _)

theorem total_line (l : Seven.parallel q V X) (m : Seven.parallel q W X)
    (z : Seven.parallel q U X) (x : Index) :
    Seven.parallel q (total V W U x) X := by
  unfold total
  simpa using line_combo (line_combo l m x.1 x.2.1) z 1 x.2.2

theorem total_collision (z : N≠0) (p : 0 < R) (h : 1 ≤ H) (g : 1 ≤ B)
    (d : dot N V=0) (e : dot N W=0) (u : dot N U=0)
    (l : sz V ≤ R) (m : sz W ≤ H*R) (k : sz U ≤ B*R) :
    ∃ x ∈ box H B, ∃ y ∈ box H B, x≠y ∧ sz (total V W U x-total V W U y) < R := by
  obtain ⟨i,s⟩ := max_coord N
  let f (x : Index) := (band (total V W U x (i+1)) R,band (total V W U x (i+2)) R)
  have t : Set.MapsTo f (box H B : Set Index) (field H B : Set (ℤ × ℤ)) := by
    intro x hx
    have v (j : Fin 3) := band_bound p ((coord _ j).trans (total_le l m k hx))
    exact mem_product.mpr ⟨v _,v _⟩
  obtain ⟨x,b,y,c,nx,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (box_large h g) t
  exact ⟨x,b,y,c,nx,projection_close p z s (total_plane _ d e u) (total_plane _ d e u) eq⟩

theorem Least.relation (a : Least T q V) (z : N≠0) (h : 1 ≤ H) (g : 1 ≤ B)
    (d : dot N V=0) (e : dot N W=0) (u : dot N U=0)
    (m : sz W ≤ H*sz V) (k : sz U ≤ B*sz V)
    (w : On T q W) (v : On T q U) :
    ∃ i j r : ℤ, (i≠0 ∨ j≠0 ∨ r≠0) ∧ |i| ≤ 200*B*H ∧ |j| ≤ 200*B ∧ |r| ≤ 200*H ∧
      i • V+j • W=r • U := by
  obtain ⟨x,b,y,c,ne,f⟩ := total_collision z (sz_pos a.onLine.1) h g d e u le_rfl m k
  have l (x : Index) := total_line a.onLine.2 w.2 v.2 x
  have r : Seven.parallel q (total V W U x-total V W U y) (T q) := by
    simpa [sub_eq_add_neg] using line_combo (l x) (l y) 1 (-1)
  have E : total V W U x-total V W U y=0 :=
    Classical.byContradiction fun o => f.not_ge (a.small _ ⟨o,r⟩)
  simp only [box,mem_product,mem_Icc] at b c
  refine ⟨x.1-y.1,x.2.1-y.2.1,y.2.2-x.2.2,?_,abs_le.mpr (by omega),
    abs_le.mpr (by omega),abs_le.mpr (by omega),?_⟩
  · by_contra i
    push Not at i
    exact ne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  simp only [total] at E
  rw [sub_smul,sub_smul,sub_smul,←sub_eq_zero]
  convert E using 1
  abel

#print axioms Least.relation

end
end ThreeCubesResearch.LG
