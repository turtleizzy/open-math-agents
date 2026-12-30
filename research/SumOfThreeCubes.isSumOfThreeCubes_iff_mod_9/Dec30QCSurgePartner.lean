import Dec30QCSurgePrism

/-! A box with one smaller width excludes all multiples of the primitive normal. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem make_vec (i : Fin 3) (hp : p.Prime) (d : a ≤ k)
    (x y z : ℤ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (l : |x| < (p:ℤ)^a) (u : |y| ≤ (p:ℤ)^k) (w : |z| ≤ (p:ℤ)^k)
    (s : (p:ℤ)^j ∣ x*U i^2+y*U (i+1)^2+z*U (i+2)^2) :
    ∃ V, V ≠ 0 ∧ |V i| < (p:ℤ)^a ∧ Box p (k+2) V ∧ (p:ℤ)^j ∣ polar V U := by
  let V := x • axis i+y • axis (i+1)+z • axis (i+2)
  have ia : i ≠ i+1 := (by decide : ∀ i : Fin 3, i ≠ i+1) _
  have ib : i ≠ i+2 := (by decide : ∀ i : Fin 3, i ≠ i+2) _
  have ab : i+1 ≠ i+2 := (by decide : ∀ i : Fin 3, i+1 ≠ i+2) _
  have m : V i=x := by simp [V,axis,ia,ib]
  have b := ((axis_size hp i).scale ((show Fit p a x from ⟨hp,l.le⟩).mono d)).add
    ((axis_size hp (i+1)).scale (show Fit p k y from ⟨hp,u⟩))
  refine ⟨V,?_,by rwa [m],(b.add ((axis_size hp (i+2)).scale
    (show Fit p k z from ⟨hp,w⟩))).mono (by omega),?_⟩
  · intro t
    rcases nz with e|e|e
    · exact e (m.symm.trans (congrFun t i))
    · exact e (by simpa [V,axis,ia.symm,ab] using congrFun t (i+1))
    exact e (by simpa [V,axis,ib.symm,ab.symm] using congrFun t (i+2))
  change (p:ℤ)^j ∣ dot V (Grad U)
  rw [swap_dot]
  simpa only [V,show ∀ X Y : Vec, dot (Grad U) (X+Y)=dot (Grad U) X+dot (Grad U) Y
    from fun X Y => by simp [dot];ring,MeshContact.dot_scale,axis_dot,Grad] using s

theorem narrow (i₀ : Fin 3) (hp : p.Prime) (d : a ≤ k) (l : j ≤ a+k+k) (U : Vec) :
    ∃ V, V ≠ 0 ∧ |V i₀| < (p:ℤ)^a ∧ Box p (k+2) V ∧ (p:ℤ)^j ∣ polar V U := by
  have w : p^j ≤ p^a*p^k*p^k := by
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hp.pos l
  obtain ⟨x,y,z,nz,u,v,b,t⟩ := prism _ _ _ (pow_pos hp.pos _) (pow_pos hp.pos _)
    w (pow_pos hp.pos _) (U i₀^2) (U (i₀+1)^2) (U (i₀+2)^2)
  rw [Nat.cast_pow] at u v b t
  exact make_vec i₀ hp d _ _ _ nz u v b t

#print axioms make_vec
#print axioms narrow
end
end Surge

end ThreeCubesResearch.QC
