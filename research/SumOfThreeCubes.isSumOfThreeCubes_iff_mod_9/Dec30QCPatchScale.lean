import Dec30QCPatchProject
import Dec30QCPatchChoice

/-! The longitudinal and transverse estimates after matching the scale to the normal height. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

variable {Y : ℕ}

structure Normalized (G₀ Z Y L Q : ℕ) : Prop where
  gpos : 0 < G₀
  zpos : 0 < Z
  lpos : 0 < L
  lo : G₀*Z^100 ≤ L^3*Q
  hi : L^3*Q ≤ G₀*Z^100*Y

theorem axial_size (s : Normalized G₀ Z Y L Q)
    (e : (Z:ℤ)^201 * |t|^3 ≤ (g:ℤ)^2*((Q:ℤ)^2*L^2)^3) :
    (Z:ℤ)*|t|^3 ≤ ((G₀:ℤ)*g*Q^2)^2*Y^2 := by
  have a : (L:ℤ)^3*Q ≤ (G₀:ℤ)*Z^100*Y := by exact_mod_cast s.hi
  have p := s.zpos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Z:ℤ)^200)
  calc
    _ = (Z:ℤ)^201*|t|^3 := by ring
    _ ≤ (g:ℤ)^2*((Q:ℤ)^2*L^2)^3 := e
    _ = ((g:ℤ)*Q^2)^2*((L:ℤ)^3*Q)^2 := by ring
    _ ≤ ((g:ℤ)*Q^2)^2*((G₀:ℤ)*Z^100*Y)^2 := by gcongr
    _ = _ := by ring

theorem lateral_size (s : Normalized G₀ Z Y L Q) (h : Chosen d Z r g) :
    (Z:ℤ)*((r:ℤ)*G₀*Q)^3 ≤ ((G₀:ℤ)*g*Q^2)^2*L^3 := by
  have a : (G₀:ℤ)*Z^100 ≤ (L:ℤ)^3*Q := by exact_mod_cast s.lo
  have b : (r:ℤ)^3 ≤ (Z:ℤ)^99*g^2 := by exact_mod_cast h.price
  calc
    _ = ((G₀:ℤ)*Q)^3*Z*r^3 := by ring
    _ ≤ ((G₀:ℤ)*Q)^3*Z*(Z^99*g^2) := by gcongr
    _ = ((G₀:ℤ)*g)^2*Q^3*(G₀*Z^100:ℤ) := by ring
    _ ≤ ((G₀:ℤ)*g)^2*Q^3*(L^3*Q:ℤ) := by gcongr
    _ = _ := by ring

theorem split_cube {x y z : ℤ} (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z)
    (s : x ≤ y+z) : x^3 ≤ 8*(y^3+z^3) := by
  rcases le_total y z with k|k
  · apply (pow_le_pow_left₀ px (show x ≤ 2*z by linarith) 3).trans
    linarith [show 0 ≤ y^3 by positivity]
  · apply (pow_le_pow_left₀ px (show x ≤ 2*y by linarith) 3).trans
    linarith [show 0 ≤ z^3 by positivity]

#print axioms axial_size
#print axioms lateral_size

end
end Patch

end ThreeCubesResearch.QC
