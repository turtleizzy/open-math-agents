import Dec27BinaryQuality

/-! Two choices of the rows give transverse solutions for complementary residues. -/
namespace ThreeCubesResearch.BinaryFamily.Rotate
open Lift

variable {R : Type*} [CommRing R] {n U z w : R}

theorem left_branch (hn : IsNilpotent n) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (hU : IsUnit U) (hz : IsUnit z) (hw : IsUnit w)
    (he : n ∣ U^3+4*z^3+3*U*w^2)
    (hk : IsUnit (32*z^3-U^3)) : Ready n U z := by
  obtain ⟨t,ht⟩ := (h2.mul hz).dvd (a:= -U)
  have hu : U= -2*z*t := by linear_combination -ht
  have m : z^2*mark 1 0 U z t=U^3+4*z^3 := by
    rw [hu]
    unfold mark X Y
    ring
  have hm := unitProduct m (residue_unit hn h3 hU hw he)
  refine assemble (a:=1) (b:=0) (c:=0) (d:=1) (t₀:=t) hn h2 h3 hU
    ?_ ?_ ?_ hm ?_ ?_ hz ((h3.mul hU).mul hw) ?_
  · rw [hu]
    unfold lin
    ring
  · convert h2.mul hz using 1
    unfold slope
    ring
  · simp [j]
  · refine unitProduct (x:= -4*z) ?_ hm
    rw [hu]
    unfold cubic mark X Y
    ring
  · refine unitProduct (x:=8*z^3) ?_ hk
    rw [hu]
    unfold k
    ring
  · convert dvd_mul_of_dvd_right he (-3*U) using 1
    linear_combination -(3*U)*m

theorem right_branch (hn : IsNilpotent n) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (hU : IsUnit U) (hz : IsUnit z) (hw : IsUnit w)
    (he : n ∣ U^3+4*z^3+3*U*w^2)
    (hk : IsUnit (4*z^3-8*U^3)) : Ready n U z := by
  obtain ⟨t,ht⟩ := hz.dvd (a:= -2*U)
  have m : z^3*mark 0 1 U z t=8*U*(U^3+4*z^3) := by
    unfold mark X Y
    linear_combination (12*z^3+U*(t^2*z^2-2*U*t*z+4*U^2))*ht
  have h8 : IsUnit (8:R) := by convert h2.pow 3 using 1; ring
  have h12 : IsUnit (12:R) := by convert (h2.pow 2).mul h3 using 1; ring
  have hm := unitProduct m ((h8.mul hU).mul (residue_unit hn h3 hU hw he))
  refine assemble (a:=0) (b:=1) (c:=1) (d:=0) (t₀:=t) hn h2 h3 hU
    ?_ ?_ ?_ hm ?_ ?_ (hz.pow 2) ((h12.mul (hU.pow 2)).mul hw) ?_
  · unfold lin
    linear_combination 4*ht
  · convert ((h2.pow 2).mul hz).neg using 1
    unfold slope
    ring
  · simp [j]
  · refine unitProduct (x:=U) ?_ hm
    unfold cubic mark X Y
    linear_combination -12*ht
  · refine unitProduct (x:=z^3) ?_ hk
    unfold k
    linear_combination -(t^2*z^2-2*U*t*z+4*U^2)*ht
  · convert dvd_mul_of_dvd_right he (-48*U^3) using 1
    linear_combination 3*U*t*z*m-24*U^2*(U^3+4*z^3)*ht

#print axioms left_branch
#print axioms right_branch

end ThreeCubesResearch.BinaryFamily.Rotate
