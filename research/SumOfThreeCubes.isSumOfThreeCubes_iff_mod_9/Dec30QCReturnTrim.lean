import Dec30QCReturnNear

/-! A common denominator can be reduced at a loss of at most the original height exponent in local precision. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem trim {D : ℤ} {A : Vec} (dn : D ≠ 0) :
    ∃ g E P, 0 < (g:ℤ) ∧ D=g*E ∧ A=g • P ∧ Axes.Reduced E P := by
  by_cases h : Axes.Reduced D A
  · exact ⟨1,D,A,by decide,by simp,by simp,h⟩
  unfold Axes.Reduced Axes.UnitAt at h
  push Not at h
  obtain ⟨p,hp,⟨E,y⟩,r⟩ := h
  choose V e using r
  have en : E ≠ 0 := fun e => dn (by rw [y,e,mul_zero])
  have lt : E.natAbs < D.natAbs := by
    rw [y,Int.natAbs_mul,Int.natAbs_natCast]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr en)
  obtain ⟨g,l,U,pg,a,b,w⟩ := trim (A:=V) en
  have pp := hp.pos
  refine ⟨(p:ℤ)*g,l,U,by positivity,by rw [y,a,mul_assoc],?_,w⟩
  ext i
  rw [e,b]
  simp [mul_assoc]
termination_by D.natAbs

structure Raw (p i h : ℕ) (U A : Vec) (D : ℤ) : Prop where
  nz : D ≠ 0
  fd : Fit p h D
  fa : Box p h A
  near : Near p i A (D • U)

theorem Raw.reduce (e : Raw p i h U A D) (s : h+j ≤ i) :
    ∃ P E, Raw p j h U P E ∧ Axes.Reduced E P := by
  obtain ⟨g,E,P,pg,d,a,r⟩ := trim (A:=A) e.nz
  have en : E ≠ 0 := fun v => e.nz (by rw [d,v,mul_zero])
  have fg : Fit p h g := e.fd.reduce (by
    rw [d,abs_mul]
    have := abs_pos.mpr en
    exact le_mul_of_one_le_right (abs_nonneg _) (by omega))
  have fe : Fit p h E := e.fd.reduce (by
    rw [d,abs_mul,abs_of_pos pg]
    exact le_mul_of_one_le_left (abs_nonneg _) (by omega))
  refine ⟨P,E,⟨en,fe,e.fa.cancel a pg.ne',Near.of_dvd ?_⟩,r⟩
  intro k
  apply fg.cancel pg.ne' s
  rw [show g*(P k-(E • U) k)=A k-(D • U) k by rw [d,a];simp;ring]
  exact e.near.dvd _

theorem Raw.unit (e : Raw p i h U A D) (r : Axes.Reduced D A) (s : 0 < i) :
    ¬ (p:ℤ) ∣ D := by
  intro d
  obtain ⟨j,nz⟩ := r _ e.fd.prime d
  have y := (dvd_pow_self _ s.ne').trans (e.near.dvd j)
  exact nz ((dvd_sub_left (dvd_mul_of_dvd_left d (U j))).mp y)

#print axioms Raw.reduce
#print axioms Raw.unit

end
end Return

end ThreeCubesResearch.QC
