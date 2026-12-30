import Dec30QCPatchScale

/-! Combining the transverse and longitudinal estimates gives an extra factor Z over critical scale. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

variable {Y : ℕ} {u : Vec}

theorem transverse (s : Normalized G₀ Z Y L Q) (h : Chosen d Z r g)
    (b : |t| ≤ 10*(C:ℤ)^2*L*Q) :
    (Z:ℤ)*((r:ℤ)*G₀*|t|)^3 ≤
      (L:ℤ)^6*((G₀:ℤ)*g*Q^2)^2*((10:ℤ)*C^2)^3 := by
  calc
    _ ≤ (Z:ℤ)*((r:ℤ)*G₀*(10*(C:ℤ)^2*L*Q))^3 := by gcongr
    _ = (L:ℤ)^3*((10:ℤ)*C^2)^3*((Z:ℤ)*((r:ℤ)*G₀*Q)^3) := by ring
    _ ≤ (L:ℤ)^3*((10:ℤ)*C^2)^3*(((G₀:ℤ)*g*Q^2)^2*L^3) :=
      mul_le_mul_of_nonneg_left (lateral_size s h) (by positivity)
    _ = _ := by ring

theorem coord_width (h : A 0^2=(L:ℤ)^2) (l : sz A ≤ L)
    (i : Fin 3) : (L:ℤ)^2*|u i| ≤ (L:ℤ)^2*|u 0|+|gap A u i| := by
  have c := (coord A i).trans l
  have a : |u 0 * A i^2| ≤ (L:ℤ)^2*|u 0| := by
    rw [abs_mul,abs_pow,mul_comm]
    gcongr
  have e : A 0^2*u i=u 0*A i^2+gap A u i := by unfold gap; ring
  have b := abs_add_le (u 0*A i^2) (gap A u i)
  rw [← e,abs_mul,abs_of_nonneg (sq_nonneg _),h] at b
  exact b.trans (add_le_add_left a _)

theorem vector_size (s : Normalized G₀ Z Y L Q) (h : Chosen d Z r g)
    (l : sz A ≤ L) (a : A 0^2=(L:ℤ)^2) (v0 : Projected A U v C L Q)
    (e : (Z:ℤ)^201 * |u 0|^3 ≤ (g:ℤ)^2*((Q:ℤ)^2*L^2)^3)
    (f : ∀ i, gap A u i=(r:ℤ)*G₀*gap A v i) :
    (Z:ℤ)*sz u^3 ≤ 8*((Y:ℤ)^2+((10:ℤ)*C^2)^3)*((G₀:ℤ)*g*Q^2)^2 := by
  obtain ⟨i,i0⟩ := max_coord u
  rw [← i0]
  have pl := s.lpos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℤ)^6)
  have x := coord_width (u:=u) a l i
  rw [f,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℤ)*G₀)] at x
  have m := split_cube (by positivity) (by positivity) (by positivity) x
  have y := transverse s h (v0.bound i)
  have z := axial_size s e
  calc
    _ = (Z:ℤ)*((L:ℤ)^2*|u i|)^3 := by ring
    _ ≤ (Z:ℤ)*(8*(((L:ℤ)^2*|u 0|)^3+((r:ℤ)*G₀*|gap A v i|)^3)) :=
      mul_le_mul_of_nonneg_left m (by positivity)
    _ = 8*((L:ℤ)^6*((Z:ℤ)*|u 0|^3)+(Z:ℤ)*((r:ℤ)*G₀*|gap A v i|)^3) := by ring
    _ ≤ 8*((L:ℤ)^6*(((G₀:ℤ)*g*Q^2)^2*Y^2)+
      (L:ℤ)^6*((G₀:ℤ)*g*Q^2)^2*((10:ℤ)*C^2)^3) := by gcongr
    _ = _ := by ring

#print axioms vector_size

end
end Patch

end ThreeCubesResearch.QC
