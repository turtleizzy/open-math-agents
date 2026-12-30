import Dec30QCLocalRational
import Dec30AxesKernel

/-! A single relation cuts the lattice search down to two coordinates and gives a square-root bound. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem short_partner (hp : p.Prime) (q : ℕ) (i : Fin 3) (U : Vec) :
    ∃ V : Vec, V ≠ 0 ∧ V i=0 ∧ Box p ((q+1)/2+1) V ∧ (p:ℤ)^q ∣ polar V U := by
  let j := (q+1)/2
  let a := i+1
  let b := i+2
  have ia : i ≠ a := (by decide : ∀ i : Fin 3, i ≠ i+1) _
  have ib : i ≠ b := (by decide : ∀ i : Fin 3, i ≠ i+2) _
  have ab : a ≠ b := (by decide : ∀ i : Fin 3, i+1 ≠ i+2) _
  obtain ⟨x,y,z,l,u,v⟩ := Axes.pigeon (p^j) (pow_pos hp.pos _) (U b^2) (U a^2)
  rw [Nat.cast_pow] at l u
  unfold Axes.Kernel at v
  rw [Nat.cast_mul,Nat.cast_pow,← pow_add] at v
  let V := x • axis a-y • axis b
  have d := ((axis_size hp a).scale (show Fit p j x from ⟨hp,l⟩)).sub
    ((axis_size hp b).scale (show Fit p j y from ⟨hp,u⟩))
  refine ⟨V,?_,by simp [V,axis,ia,ib],d.mono (by unfold j;omega),?_⟩
  · intro h
    rcases z with g|g
    · exact g (by simpa [V,axis,ab] using congrFun h a)
    exact g (by simpa [V,axis,ab.symm] using congrFun h b)
  · change (p:ℤ)^q ∣ dot V (Grad U)
    unfold V
    rw [MeshContact.dot_sub,swap_dot,swap_dot (y • _),MeshContact.dot_scale,
      MeshContact.dot_scale,axis_dot,axis_dot]
    exact (pow_dvd_pow _ (by unfold j;omega : q ≤ j+j)).trans v

theorem cross_track (e : (p:ℤ)^j ∣ polar W U) (f : (p:ℤ)^j ∣ polar V U) :
    Track p j (cross W V) U := by
  unfold Track
  rw [MeshContact.cross_nested]
  apply Near.of_dvd
  intro i
  rw [Pi.zero_apply,sub_zero]
  exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left f _)

#print axioms short_partner
#print axioms cross_track
end
end Local

end ThreeCubesResearch.QC
