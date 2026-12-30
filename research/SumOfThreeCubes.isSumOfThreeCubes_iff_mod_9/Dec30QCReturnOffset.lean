import Dec30QCReturnLine

/-! Two affine observations bound a denominator and offset for their line without using the height of the point itself. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def axis (i : Fin 3) : Vec := fun j => if j=i then 1 else 0

theorem axis_dot (i : Fin 3) (U : Vec) : dot U (axis i)=U i := by
  fin_cases i <;> simp [axis,dot]

theorem axis_size (hp : p.Prime) (i : Fin 3) : Box p 0 (axis i) := by
  intro j
  exact ⟨hp,by unfold axis;split <;> simp⟩

theorem offset (f : Box p h W) (g : Box p h v)
    (x : Fit p h (dot W U)) (y : Fit p h (dot v U)) (e : cross W v ≠ 0) :
    ∃ (A : Vec) (D t : ℤ), D ≠ 0 ∧ Fit p (2*h+2) D ∧ Box p (2*h+2) A ∧
      A+t • cross W v=D • U := by
  obtain ⟨i,nz⟩ := exists_coord e
  let A := cross (cross (cross W v) U) (axis i)
  have a : Box p (2*h+2) A := by
    unfold A
    rw [MeshContact.cross_nested W v U]
    exact (((g.scale x).sub (f.scale y)).cross (axis_size x.prime i)).mono (by omega)
  refine ⟨A,_,U i,nz,((f.cross g) i).mono (by omega),a,?_⟩
  unfold A
  rw [MeshContact.cross_nested,axis_dot,axis_dot,sub_add_cancel]

theorem vanishing (W v : Vec) : dot W (cross W v)=0 := by simp [dot,cross];ring

theorem paired_raw (s : Simple W) (f : Box p h W) (g : Box p h v)
    (x : Fit p h (dot W U)) (y : Fit p h (dot v U)) (e : cross W v ≠ 0)
    (k : Fit p h n) (z : cube U ≡ n [ZMOD (p:ℤ)^i])
    (u : (p:ℤ)^i ∣ polar (cross W v) U) (d : 4+j*2 ≤ i) :
    ∃ P E, Raw p j (26*h+57) U P E := by
  obtain ⟨A,D,t,dn,df,ah,r⟩ := offset f g x y e
  obtain ⟨P,E,b⟩ := line_raw ah ((f.cross g).mono (by omega)) (k.mono (by omega)) df dn
    (s.leading (vanishing _ _) e) d r z u
  rw [show 26*h+57=13*(2*h+2)+31 by omega]
  exact ⟨_,_,b⟩

#print axioms offset
#print axioms paired_raw

end
end Return

end ThreeCubesResearch.QC
