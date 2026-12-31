import Dec30LGRead

/-! A planar set of well-separated lattice vectors has an injective two-coordinate binning. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

def band (a R : ℤ) := 2*a/R

theorem band_bound (p : 0 < R) (l : |a| ≤ B*R) :
    band a R ∈ Icc (-2*B) (2*B) := by
  obtain ⟨e,g⟩ := abs_le.mp l
  refine mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le p).mpr (by linarith),?_⟩
  have u := (Int.ediv_lt_iff_lt_mul p).mpr
    (show 2*a < (2*B+1)*R by linarith)
  unfold band
  omega

theorem band_near (p : 0 < R) (e : band a R=band c R) : 2*|a-c| < R := by
  have f (x : ℤ) : band x R*R ≤ 2*x := Int.ediv_mul_le _ p.ne'
  have g (x : ℤ) : 2*x < (band x R+1)*R := Int.lt_ediv_add_one_mul_self _ p
  have u := f a
  have v := g a
  rw [e] at u v
  rw [←abs_of_pos (by decide : (0:ℤ)<2),←abs_mul,abs_lt]
  constructor <;> linarith [f c,g c]

theorem turn_dot (i : Fin 3) (N V : Vec) :
    dot N V=N i*V i+(N (i+1)*V (i+1)+N (i+2)*V (i+2)) := by
  fin_cases i <;> simp [dot] <;> ring

theorem height_from_two (p : 0 < R) (nz : N ≠ 0) (m : |N i| = sz N)
    (d : dot N V=0) (x : 2*|V (i+1)| < R) (y : 2*|V (i+2)| < R) :
    sz V < R := by
  have z : |V i| < R := by
    apply lt_of_mul_lt_mul_left _ (sz_nonneg N)
    have t (j : Fin 3) : |N j*V j| ≤ sz N*|V j| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (coord _ _) (abs_nonneg _)
    rw [turn_dot i] at d
    rw [←m,←abs_mul]
    rw [eq_neg_of_add_eq_zero_left d,abs_neg,m]
    apply (abs_add_le _ _).trans_lt
    apply (add_le_add (t _) (t _)).trans_lt
    rw [←mul_add]
    exact mul_lt_mul_of_pos_left (by omega) (sz_pos nz)
  obtain ⟨j,jh⟩ := max_coord V
  rw [←jh]
  rcases (show ∀ i j : Fin 3, j=i ∨ j=i+1 ∨ j=i+2 by decide) i j with e|e|e
  all_goals rw [e];omega

theorem projection_close (p : 0 < R) (nz : N ≠ 0) (m : |N i| = sz N)
    (d : dot N X=0) (l : dot N Z=0)
    (e : (band (X (i+1)) R,band (X (i+2)) R) =
      (band (Z (i+1)) R,band (Z (i+2)) R)) : sz (X-Z) < R := by
  apply height_from_two p nz m
  · rw [show dot N (X-Z)=dot N X-dot N Z by simp [dot];ring,d,l,sub_zero]
  · exact band_near p (congrArg Prod.fst e)
  exact band_near p (congrArg Prod.snd e)

#print axioms projection_close

end
end ThreeCubesResearch.LG
