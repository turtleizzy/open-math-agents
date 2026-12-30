import Dec30NXArcGrowth
import Dec30NXCompare

/-! Two-sided bounds of exponents 63/201 and 70/201 at fixed precision. -/

namespace ThreeCubesResearch.NX
open MarkedShift

set_option maxHeartbeats 2000000

namespace SplitShift
open Filter

structure Profile (n M σ C x₀ c₀ H j : ℤ) : Prop where
  row : Dec27GE.Row n x₀ c₀ (H^2-4*j)
  output : ∃ y z : ℤ, y+z=c₀ ∧ y-z=H ∧ x₀^3+y^3+z^3=n+3*c₀*j
  positive : 0<c₀
  signed : 0<σ*j
  narrow : 4*(σ*j)<H
  precise : M∣j
  pair : Compared C (c₀^201) (H^63)
  error : Compared C ((σ*j)^201) (H^70)

variable {n M σ C : ℤ}

theorem Run.rows (r : Run n M σ) :
    ∃ C : ℤ, 0<C ∧ ∀ Z : ℤ, ∃ x₀ c₀ H j : ℤ,
      Z<c₀ ∧ Z<σ*j ∧ Z<H ∧ Profile n M σ C x₀ c₀ H j := by
  obtain ⟨a,b,d⟩ := r.positive
  obtain ⟨u,up,e⟩ := r.lsj.compare r.lh (by decide) (by decide) b a
  obtain ⟨v,_,f⟩ := r.lc.compare r.lh (by decide) (by decide) d a
  let C := max u v
  have gap := ((r.lsj.scale 4).pad (j:=201) (by decide)).less r.lh (by decide) a
  refine ⟨C,lt_of_lt_of_le up (le_max_left _ _),fun Z => ?_⟩
  obtain ⟨i,g,h,k,l,m,p⟩ := (gap.and <| (e C (le_max_left _ _)).and <|
    (f C (le_max_right _ _)).and <| (r.lc.grows (by decide) d (max Z 0)).and <|
    (r.lsj.grows (by decide) b (max Z 0)).and (r.lh.grows (by decide) a Z)).exists
  have vj := r.step i
  obtain ⟨j,dj,ej,⟨hr,hk⟩,y,z,hyz,hd,hf⟩ := vj.hit
  have ej' : j=r.j i := by omega
  subst j
  refine ⟨x (r.t i) (r.a i) (r.v i),c (r.B i) (r.v i),-r.A i,r.j i,
    by omega,by omega,p,⟨by simpa only [neg_sq] using hr,by simpa only [neg_sq] using hk⟩,
    ⟨z,y,by omega,by omega,by linear_combination hf⟩,by omega,by omega,g,dj,k,h⟩

theorem fixed_precision (hn : n≠0) (hm : 0<M)
    (hc : Allowed n M) (hs : σ^2=1) :
    ∃ C : ℤ, 0<C ∧ ∀ Z : ℤ, ∃ x₀ c₀ H j : ℤ,
      Z<c₀ ∧ Z<σ*j ∧ Z<H ∧ Profile n M σ C x₀ c₀ H j := by
  obtain ⟨r⟩ := run hn hm hc hs
  exact r.rows

#print axioms Run.rows
#print axioms fixed_precision
end SplitShift

end ThreeCubesResearch.NX
