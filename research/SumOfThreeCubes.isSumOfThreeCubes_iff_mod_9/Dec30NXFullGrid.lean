import Dec30NXTriLift

/-! At every nonzero level divisible by nine the individual coordinates are cubes at all powers of the level on a dense family. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Toric

variable {n : ℤ}

theorem positive_nine (hn : 9 ∣ n) (nz : 0<n) :
    ∃ a b c d, Mixed n a b c d ∧ Full n a b c d := by
  obtain ⟨k,hk⟩ := hn
  have hw : 3 ∣ 3*k := dvd_mul_right _ _
  have e : n=3*(3*k) := by omega
  have hn : 9 ∣ 3*(3*k) := ⟨k,by ring⟩
  rw [e]
  have p := Degree14.mixed (w:=3*k) (by omega) hw
  obtain ⟨an,bn,cn⟩ := p.row.nz p.dn
  obtain ⟨i,j,l⟩ := Degree14.residues hw
  refine ⟨_,_,_,_,p,⟨an,deep hn i⟩,⟨bn,by simpa using (deep hn j).neg⟩,cn,?_⟩
  exact (deep hn l).scale _

theorem full_start (hn : 9 ∣ n) (nz : n≠0) :
    ∃ a b c d, Mixed n a b c d ∧ Full n a b c d := by
  rcases lt_or_gt_of_ne nz with h|h
  · obtain ⟨a,b,c,d,p,⟨an,i⟩,⟨bn,j⟩,cn,k⟩ :=
      positive_nine (dvd_neg.mpr hn) (neg_pos.mpr h)
    rw [← neg_neg n]
    exact ⟨_,_,_,_,p.minus,⟨neg_ne_zero.mpr an,i.minus.neg⟩,
      ⟨neg_ne_zero.mpr bn,j.minus.neg⟩,neg_ne_zero.mpr cn,k.minus.neg⟩
  exact positive_nine hn h

theorem full_grid (hn : 9 ∣ n) (nz : n≠0) : Grid n (Full n) := by
  obtain ⟨a,b,c,d,p,q⟩ := full_start hn nz
  exact grid_of p nz (full_stable hn nz) q

theorem full_dense (hn : 9 ∣ n) (nz : n≠0) (f : Polynomial ℚ[X]) (hf : f≠0) :
    ∃ A B C D, Mixed n A B C D ∧ Full n A B C D ∧ A*D<0 ∧
      testPoly f (rat D C) (rat D A)≠0 :=
  (full_grid hn nz).dense f hf

#print axioms full_start
#print axioms full_grid
#print axioms full_dense

end Toric

end ThreeCubesResearch.NX
