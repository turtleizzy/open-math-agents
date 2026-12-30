import Dec30LBGradient

/-! Pointwise elimination of one scalar on a whole congruence class of short lifts. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {n : ℤ} {T : ℕ → Vec}
open DyadicCount RootBarrier

structure Ball (n : ℤ) (C q : ℕ) (Z X : Vec) : Prop where
  residue : FX.Mesh.congr q X Z
  cube_eq : (q:ℤ)^2 ∣ cube X-n
  bound : sz X^3 ≤ (C:ℤ)*(q:ℤ)^4

theorem product_small (qp : 0 < q) (w : tight (216*C) q W)
    (b : sz X^3 ≤ (C:ℤ)*(q:ℤ)^4) : 6*sz W*sz X < (q:ℤ)^2 := by
  have p := sz_nonneg W
  have x := sz_nonneg X
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  unfold tight at w
  calc
    _ = (6*sz W)^3 * sz X^3 := mul_pow ..
    _ ≤ (6*sz W)^3 * ((C:ℤ)*(q:ℤ)^4) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = ((↑(216*C:ℕ):ℤ)*sz W^3)*(q:ℤ)^4 := by push_cast;ring
    _ < (q:ℤ)^2*(q:ℤ)^4 := mul_lt_mul_of_pos_right w (by positivity)
    _ = _ := by ring

theorem in_plane (qp : 0 < q) (qm : q.Coprime (3*n.natAbs))
    (i : Ball n C q Z X) (j : Ball n C q Z Y)
    (a : near q W (Grad Z)) (t : tight (216*C) q W) :
    dot W (Y-X) = 0 := by
  obtain ⟨L,e⟩ := gradient_unit i.cube_eq (Nat.coprime_mul_iff_right.mp qm).2
  have v : near q W (Grad X) := (near.change fun k =>
    Int.modEq_iff_dvd.mpr (i.residue.grad k)).mp a
  have m : FX.Mesh.congr q Y X := by
    intro k
    simpa using dvd_sub (j.residue k) (i.residue k)
  have eq := FX.Quad.compare_one qp (good_three qm) i.cube_eq j.cube_eq
    m (v.multiple e) (by linarith only [product_small qp t i.bound,product_small qp t j.bound])
  rw [show dot W (Y-X) = dot W Y-dot W X by simp [dot];ring,eq,sub_self]

#print axioms in_plane

end
end ThreeCubesResearch.LB
