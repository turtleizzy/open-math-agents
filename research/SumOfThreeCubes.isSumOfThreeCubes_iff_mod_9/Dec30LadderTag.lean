import Dec30LadderStamp
import Dec30LadderAffine
import Dec29SwitchDrop

/-! One unit horizontal coordinate gives simultaneous congruences for all marked samples. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Block Switch

structure Tag (A W : Vec) (B : ℕ) (d : Sample) : Prop where
  lat : Lattice A W B d.x d.y
  lift : ∃ z : ℤ, Mark A W B d.x d.y z ∧ (B:ℤ)∣d.k-d.g*z

variable {B q : ℕ} {A W Z : Vec} {d : Sample} {x y z : ℤ}

theorem Tag.lower (h : Tag A W q d) (b : B∣q)
    (w : ∀ i, (B:ℤ)∣Z i-W i) : Tag A Z B d := by
  obtain ⟨z,⟨t,j,k,l⟩,v⟩ := h.lift
  have c (i : Fin 3) : W i ≡ Z i [ZMOD (B:ℤ)] := Int.modEq_iff_dvd.mpr (w i)
  have e (i : Fin 3) : slope A W i ≡ slope A Z i [ZMOD (B:ℤ)] :=
    ((Int.ModEq.refl (A 0^2)).mul ((c i).pow 2)).sub
      (((c 0).pow 2).mul (Int.ModEq.refl (A i^2)))
  have db : (B:ℤ)∣(q:ℤ) := Int.natCast_dvd_natCast.mpr b
  refine ⟨Lattice.lower h.lat b w,z,⟨t,?_,?_,?_⟩,db.trans v⟩
  · exact Int.modEq_iff_dvd.mp (((Int.ModEq.refl t).mul (e 1)).symm.trans
      (Int.modEq_iff_dvd.mpr (db.trans j)))
  · exact Int.modEq_iff_dvd.mp (((Int.ModEq.refl t).mul (e 2)).symm.trans
      (Int.modEq_iff_dvd.mpr (db.trans k)))
  · exact Int.modEq_iff_dvd.mp (((Int.ModEq.refl t).mul ((c 0).pow 2)).symm.trans
      (Int.modEq_iff_dvd.mpr (db.trans l)))

theorem reference (a : IsCoprime (B:ℤ) x) (h : Mark A W B x y z) :
    ∃ v : ℤ, (B:ℤ)∣coeff A 0-v*slope A W 1 := by
  obtain ⟨t,⟨r,e⟩,_⟩ := h
  obtain ⟨u,w,l⟩ := a
  refine ⟨w*t,⟨u*coeff A 0+w*r,?_⟩⟩
  linear_combination w*e - coeff A 0*l

theorem all_along {v : ℤ} (h : (B:ℤ)∣coeff A 0-v*slope A W 1) (q : Tag A W B d) :
    Along (B:ℤ) (v*slope A W 2) (coeff A 0*v*W 0^2) (scaled (coeff A 0) d) := by
  obtain ⟨u,f⟩ := h
  obtain ⟨a,g⟩ := q.lat
  obtain ⟨z,⟨t,⟨b,i⟩,_,⟨c,j⟩⟩,⟨e,k⟩⟩ := q.lift
  constructor
  · refine ⟨u*d.y-v*a,?_⟩
    dsimp [scaled]
    linear_combination d.y*f-v*g
  · refine ⟨coeff A 0*(e+d.g*c)+d.g*(W 0^2)*(t*u-v*b),?_⟩
    dsimp [scaled]
    linear_combination coeff A 0*(k+d.g*j)+d.g*(W 0^2)*(t*f-v*i)

#print axioms Tag.lower
#print axioms all_along

end ThreeCubesResearch.Ladder
