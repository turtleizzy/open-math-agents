import Dec30QCPatchLocal

/-! Rotate the largest coordinate first and allow cancellation of common factors without changing the excluded height budget. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

open RootBarrier

theorem Screen.rotate (s : Screen n T D A d X R Z) (i : Fin 3) :
    Screen n (fun q => turn i (T q)) D (turn i A) d X R Z := by
  refine ⟨s.frame,⟨fun q r u v h j => s.row.compatible q r u v h (i+j),fun q u => ?_⟩,
    fun q h => ?_,fun m p w j => s.tests m p w (i+j),(turn_le _ _).trans s.height,
    s.size,s.cost,s.dp,s.dn,s.nc⟩
  · simpa only [turn_cube] using s.row.precise q u
  · exact (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) 3).trans (s.growth q h)

theorem Screen.reduced (s : Screen n T D A d X R Z) (h : Axes.Reduced D A) :
    D.natAbs=1 := by
  by_contra k
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd k
  have hd := Int.natCast_dvd.mpr dv
  obtain ⟨j,b⟩ := s.range hp hd
  obtain ⟨i,hi⟩ := max_coord A
  apply (s.rotate i).no_pole b ⟨j,rfl⟩ hp hd
  · intro q hq w
    obtain ⟨k,nz⟩ := h _ hq w
    exact ⟨k-i,by simpa [turn] using nz⟩
  · apply le_antisymm (coord _ _)
    simpa [turn,hi] using turn_le i A

theorem Screen.divide (s : Screen n T D A d X R Z)
    (hp : p.Prime) (w : D=(p:ℤ)*t) (e : ∀ i, A i=(p:ℤ)*V i) :
    Screen n T t V (d*p) X R Z := by
  refine ⟨s.frame,s.row,s.growth,fun m u v i => ?_,?_,?_,s.cost,mul_pos s.dp hp.pos,?_,s.nc⟩
  · rw [show (↑(d*p:ℕ):ℤ)*(V i-t*T m i)=(d:ℤ)*(A i-D*T m i) by
      rw [w,e,Nat.cast_mul];ring]
    exact s.tests m u v i
  · apply FX.Mesh.bound
    intro i
    have z := (coord A i).trans s.height
    rw [e,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at z
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hp.pos)).trans z
  · have v := s.size
    rwa [w,Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc] at v
  · exact fun z => s.dn (by rw [w,z,mul_zero])

#print axioms Screen.reduced
#print axioms Screen.divide

end
end Patch

end ThreeCubesResearch.QC
