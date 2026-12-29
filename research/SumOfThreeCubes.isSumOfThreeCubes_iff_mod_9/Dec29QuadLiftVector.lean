import Dec29BlockRecover
import Dec29SpliceGeometry

/-! Integral tangent vectors, their minors and their sizes under a change of basis. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {X Y Z : Vec} {a b c d : ℤ}

theorem mix_polar (a b : ℤ) (X Y Z : Vec) :
    polar (mix a b X Y) Z = a*polar X Z+b*polar Y Z := by
  unfold mix polar
  ring

theorem mix_cross (a b c d : ℤ) (X Y : Vec) :
    cross (mix a b X Y) (mix c d X Y) = (a*d-b*c) • cross X Y := by
  ext i
  fin_cases i <;> simp [cross,mix] <;> ring

theorem independent (p : cross X Y≠0) (u : a*d-b*c≠0) :
    cross (mix a b X Y) (mix c d X Y)≠0 := by
  rw [mix_cross]
  exact smul_ne_zero u p

theorem mix_tangent {B t : ℤ} (u : B∣polar X Z+t*polar Y Z) (v : B∣b-t*a) :
    B∣polar (mix a b X Y) Z := by
  rw [mix_polar,show a*polar X Z+b*polar Y Z =
      a*(polar X Z+t*polar Y Z)+(b-t*a)*polar Y Z by ring]
  exact dvd_add (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_left v _)

def Box (B : ℤ) (V : Vec) := ∀ i, |V i| ≤ B

theorem Box.mix {C E : ℤ} (x : Box C X) (y : Box E Y) (a b : ℤ) :
    Box (|a| *C+|b| *E) (mix a b X Y) := by
  intro i
  unfold Splice.mix
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (x i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (y i) (abs_nonneg _))

theorem Box.bound (X : Vec) : ∃ C : ℤ, 0< C ∧ Box C X := by
  obtain ⟨k,w⟩ := Block.width_exists X
  exact ⟨2^k,by positivity,w⟩

#print axioms independent
#print axioms mix_tangent
#print axioms Box.bound

end ThreeCubesResearch.QuadLift
