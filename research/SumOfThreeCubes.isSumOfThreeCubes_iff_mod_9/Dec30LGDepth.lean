import Dec30LGPlane

/-! An odd scalar on the plane detects the dyadic range where the planar lattice can still change shape. -/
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

def Alive (T : ℕ → Vec) (q : ℕ) (N : Vec) : Prop :=
  ∃ c : ℤ, ¬ 2 ∣ c ∧ (q:ℤ) ∣ c*polar N (T q)

theorem change_polar (s : Row n T) (p : 0 < q) (d : m ∣ q) (N : Vec) :
    (m:ℤ) ∣ polar N (T q)-polar N (T m) := by
  have g : FX.Mesh.congr m (T q) (T m) :=
    s.compatible m q (Nat.pos_of_dvd_of_pos d p) p d
  exact g.grad.pairing N

theorem Alive.down (a : Alive T q N) (s : Row n T) (p : 0 < q) (d : m ∣ q) :
    Alive T m N := by
  obtain ⟨c,o,v⟩ := a
  refine ⟨c,o,?_⟩
  have u := (Int.ofNat_dvd.mpr d).trans v
  rw [show c*polar N (T m)=c*polar N (T q)-c*(polar N (T q)-polar N (T m)) by ring]
  exact dvd_sub u (dvd_mul_of_dvd_right (change_polar s p d N) _)

theorem Alive.odd (a : Alive T q N) (s : Row n T) (p : 0 < q) (h : ¬2 ∣ d) :
    Alive T (q*d) N := by
  obtain ⟨c,o,v⟩ := a
  have f : 0 < d := Nat.pos_of_ne_zero (by rintro rfl;exact h (dvd_zero _))
  have k := change_polar s (mul_pos p f) (dvd_mul_right q d) N
  have e : (q:ℤ) ∣ c*polar N (T (q*d)) := by
    rw [show c*polar N (T (q*d))=c*(polar N (T (q*d))-polar N (T q))+c*polar N (T q) by ring]
    exact dvd_add (dvd_mul_of_dvd_right k _) v
  have b : ¬(2:ℤ) ∣ (d:ℤ) := by exact_mod_cast h
  refine ⟨c*d,fun g => (Int.prime_two.dvd_or_dvd g).elim o b,?_⟩
  rw [Nat.cast_mul,mul_right_comm]
  exact mul_dvd_mul_right e _

theorem line_plane (p : FX.Mesh.congr q V (c • Grad X)) (d : dot N V=0) :
    (q:ℤ) ∣ c*polar N X := by
  have k := p.pairing N
  rw [d,zero_sub,dvd_neg] at k
  rw [show c*polar N X=dot N (c • Grad X) by simp [polar,dot,Grad];ring]
  exact k

theorem half (z : ¬Alive T (q*2) N) (w : On T (q*2) W) (d : dot N W=0)
    (s : Row n T) (p : 0 < q) :
    ∃ U, On T q U ∧ W=(2:ℤ) • U := by
  obtain ⟨nz,c,h⟩ := w
  have e : (2:ℤ) ∣ c := Classical.byContradiction fun y =>
    z ⟨c,y,line_plane (q:=q*2) (X:=T (q*2)) (c:=c) h d⟩
  obtain ⟨r,rfl⟩ := e
  choose F t using h
  let U : Vec := r • Grad (T (q*2))+(q:ℤ) • F
  have e : W=(2:ℤ) • U := by
    funext i
    have l := t i
    push_cast at l
    simp [U,Grad]
    linear_combination l
  refine ⟨U,⟨fun f => nz (by rw [e,f,smul_zero]),r,fun i => ?_⟩,e⟩
  have f : FX.Mesh.congr q (T (q*2)) (T q) :=
    s.compatible q _ p (by positivity) (dvd_mul_right _ _)
  rw [show U i-r*T q i^2=r*(Grad (T (q*2)) i-Grad (T q) i)+q*F i by simp [U,Grad];ring]
  exact dvd_add (dvd_mul_of_dvd_right (f.grad i) _) (dvd_mul_right _ _)

#print axioms Alive.odd
#print axioms half

end
end ThreeCubesResearch.LG
