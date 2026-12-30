import Dec30NXDuoStable

/-! A dense family with local cube conditions at every power of the level and at every power of three. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Toric

variable {a b c d n : ℤ}

theorem Mixed.minus (p : Mixed n a b c d) : Mixed (-n) (-a) (-b) (-c) (-d) := by
  obtain ⟨i,j,k,h⟩ := p.pr
  exact ⟨p.row.neg,⟨-i,-j,-k,by linear_combination h⟩,neg_ne_zero.mpr p.dn,
    by rw [neg_mul_neg]; exact p.sign⟩

theorem seven (h : n%9=7) (o : n%2=1) :
    ∃ a b c d, Mixed n a b c d ∧ Checked n a b c d := by
  obtain ⟨u,s,p⟩ := Degree12.frame o
  have hp := p.mixed
  obtain ⟨an,bn,cn⟩ := hp.row.nz hp.dn
  have cp : IsCoprime 3 n := ⟨-(n/3),1,by omega⟩
  obtain ⟨a,b,c⟩ := p.local_n cp
  obtain ⟨A,B,C⟩ := p.local_3 h
  exact ⟨_,_,_,_,hp,⟨an,A,a⟩,⟨bn,B,b⟩,⟨cn,C,c⟩⟩

theorem checked_start (o : n%2=1) (h : n%9=2 ∨ n%9=7) :
    ∃ a b c d, Mixed n a b c d ∧ Checked n a b c d := by
  rcases h with h|h
  · obtain ⟨a,b,c,d,p,i,j,k⟩ := seven (n:= -n) (by omega) (by omega)
    rw [← neg_neg n]
    exact ⟨_,_,_,_,p.minus,i.minus,j.minus,k.minus⟩
  exact seven h o

theorem checked_grid (o : n%2=1) (h : n%9=2 ∨ n%9=7) :
    Grid n (Checked n) := by
  obtain ⟨a,b,c,d,p,q⟩ := checked_start o h
  have hn : n≠0 := by omega
  have cp : IsCoprime 3 n := by
    rcases h with h|h
    · exact ⟨n/3+1,-1,by omega⟩
    exact ⟨-(n/3),1,by omega⟩
  exact grid_of p hn (checked_stable hn cp) q

theorem checked_dense (o : n%2=1) (h : n%9=2 ∨ n%9=7)
    (f : Polynomial ℚ[X]) (hf : f≠0) :
    ∃ A B C D, Mixed n A B C D ∧ Checked n A B C D ∧ A*D<0 ∧
      testPoly f (rat D C) (rat D A)≠0 :=
  (checked_grid o h).dense f hf

#print axioms checked_start
#print axioms checked_grid
#print axioms checked_dense

end Toric

end ThreeCubesResearch.NX
