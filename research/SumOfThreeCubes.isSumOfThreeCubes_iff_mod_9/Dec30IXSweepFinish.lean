import Dec30IXSweepLast
import Dec30IXSweepBase
import Dec30IXSweepStep
import Dec30IXSweepEnd

/-! Combining the p-adic and archimedean inequalities on three successive changes. -/
namespace ThreeCubesResearch.IX.Sweep

set_option maxHeartbeats 1000000

variable {x y z : Node}

/-- The two angular projections of the linear denominator, together
with the comparison obtained from the shared derivative. -/
theorem angle (b d d' : ℝ) (h : Core x) (j0 : 0 ≤ x.j)
    (ub : x.up+x.j-x.q ≤ U*x.B) (vb : x.vp+x.j-x.q ≤ σ*x.B)
    (hd : d+x.l ≤ x.V) (hd' : d'+x.l ≤ x.vp)
    (proj : x.up ≤ max (d'+x.j) (x.vp+x.j-b*x.B))
    (tangent : 0 < x.l →
      x.l+x.u ≤ max x.V (max (d+x.vp-d') (d+x.l+x.up-d'))) :
    Interval x b := by
  refine ⟨j0,ub,vb,?_⟩
  rcases le_max_iff.mp proj with q|q
  · have t : x.up+x.l ≤ x.vp+x.j := by linarith
    rcases le_or_gt x.l 0 with u|u
    · exact .inl ⟨t,by linarith [h.uv]⟩
    rcases le_max_iff.mp (tangent u) with r|r
    · exact .inl ⟨t,by linarith⟩
    rcases le_max_iff.mp r with v|v
    · exact .inr (.inl ⟨t,by linarith⟩)
    · exact .inl ⟨t,by linarith⟩
  · exact .inr (.inr (by linarith))

structure Meeting (x : Node) : Prop where
  core : Core x
  data : ∃ m n n' v v', Edge x m ∧ Jets x m n n' v v' ∧ Change x v v'

structure Next (x y : Node) : Prop where
  interval : ∀ b ≤ y.l, Interval x b
  normal : x.q ≤ 0 ∨ (x.sp=0 ∧ Content x)

theorem Meeting.base (h : Meeting x) : 83/1000 < x.l := by
  obtain ⟨m,n,n',v,v',ed,j,ch⟩ := h.data
  rcases lt_or_ge (β x.w) 0 with b|b
  · rcases (ed.branches h.core j ch).2 b with k|k
    · exact twoBase h.core k
    · exact threeBase h.core k
  · linarith [(ed.shared.large b).1]

theorem Meeting.step (h : Meeting x) (v : Meeting y) (f : Next x y) :
    117/1000 < x.l := by
  obtain ⟨m,n,n',a,a',ed,j,ch⟩ := h.data
  rcases lt_or_ge (β x.w) 0 with b|b
  · rcases f.normal with q|⟨s,_⟩
    · have i := f.interval _ v.base.le
      rcases (ed.branches h.core j ch).2 b with k|k
      · exact (twoStep h.core k i q).elim
      · exact threeStep h.core k i q
    · exact (b.not_ge (ed.incoming j ch s).2).elim
  · exact (ed.shared.large b).1

/-- Three successive changing edges cannot satisfy the real exponent
hypotheses obtained after taking limits along a subsequence. -/
theorem noThree (a : Meeting x) (b : Meeting y) (d : Meeting z)
    (f : Next x y) (p : Next y z) : False := by
  obtain ⟨m,n,n',v,v',ed,j,ch⟩ := a.data
  have i := f.interval _ (b.step d p).le
  rcases f.normal with q|⟨u,c⟩
  · rcases (ed.branches a.core j ch).1 with k|k
    · exact twoStep a.core k (f.interval _ b.base.le) q
    · exact generalEnd a.core k (a.step b f).le i q
  · exact unitEnd a.core (ed.incoming j ch u).1 i c

#print axioms angle
#print axioms Meeting.base
#print axioms Meeting.step
#print axioms noThree

end ThreeCubesResearch.IX.Sweep
