import Dec30IXWideSecond

/-! A height lower bound and a bound on the resultant order at a change of quadratic law. -/
namespace ThreeCubesResearch.IX.Wide

open ThreeCubesResearch.IX.Apex (JetOrder Shear)

set_option maxHeartbeats 1600000

variable {w z t m n n' v s r y g l : ℝ}

structure Price (w z r y g l : ℝ) : Prop where
  growth : a-1/2+a*w-η*g-a*y ≤ l
  den : g ≤ U-κ*w-c*y
  g0 : 0 ≤ g
  y0 : 0 ≤ y
  w1 : w ≤ W
  z0 : 0 ≤ z
  r0 : 0 ≤ r
  resultant : (2*L*w+y+(2*c-1)*z+r ≤ ρmax) ∨
    (κ*w+c*y+c*z+r ≤ ρmax)

structure Cost (l x : ℝ) : Prop where
  loss : -36/1000 < x
  height : 1072/10000 < l
  strong : x ≤ 0 → 139/1000 < l

theorem Price.large (p : Price w z r y g l)
    (h : Δ+(c-1/2)*y ≤ (2*τ-1/2)*w) : 139/1000 < l := by
  obtain ⟨u,v,q,y₀,w₁,z₀,r₀,hx⟩ := p
  unfold Δ c τ a η κ U W at *
  linarith

theorem Price.small (p : Price w z r y g l)
    (ht : 0 ≤ t) (hy : y ≤ z) (hs : 3*y ≤ w+z+2*t)
    (h : Δ+(c-1/2)*z+t+r/2-y/2 ≤ (2*τ-1/2)*w) : 1072/10000 < l := by
  obtain ⟨u,v,q,y₀,w₁,z₀,r₀,hx⟩ := p
  unfold Δ c τ a η κ U W L ρmax at *
  rcases hx with f|f <;> linarith

theorem Price.zero (p : Price w z r y g l) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hy : y ≤ t)
    (h : (w-z+r-t)/2 ≤ H w z t) : Cost l (z-r) := by
  have hh := bar hw p.z0 ht h
  have hg : 139/1000 < l := by
    apply p.large
    unfold c at hh ⊢
    linarith [p.r0,p.z0]
  refine ⟨?_,by linarith,fun _ => hg⟩
  have u := p.w1
  unfold H at h
  unfold W at u
  unfold Δ c τ U at h
  rcases le_max_iff.mp h with b|b <;> linarith [p.z0]

theorem Price.positive (p : Price w z r y g l)
    (ht : 0 ≤ t) (hy : y ≤ z) (hs : 3*y ≤ w+z+2*t)
    (h : Δ+(c-1/2)*z+t+r/2-y/2 ≤ (2*τ-1/2)*w) :
    Cost l (z-r) := by
  refine ⟨?_,p.small ht hy hs h,?_⟩
  · have u := p.w1
    unfold W at u
    unfold Δ c τ at h
    linarith [p.z0]
  · intro t1
    apply p.large
    unfold c at *
    linarith

#print axioms Price.large
#print axioms Price.small
#print axioms Price.zero
#print axioms Price.positive

theorem Price.cost (p : Price w z r y g l)
    (hw : 0 ≤ w) (ht : 0 ≤ t)
    (j : JetOrder (-z) m n 0 v) (k : JetOrder (2*w-t) (m+w) n' s (w+v))
    (f : Shear w m n n') (hv : v = -z+r)
    (hcurv : 2*w-t ≤ w+v+3*s)
    (hy : y = max 0 (w-m))
    (hh : v+min w s ≤ Bound w z t) :
    Cost l (z-r) := by
  have z₀ := p.z0
  have r₀ := p.r0
  have x1 := coarse w z t p.w1 z₀ ht
  have x2 : v+min w s < w-max z t :=
    (hh.trans (min_le_right _ _)).trans_lt x1
  have x3 : v+min w s ≤ H w z t := hh.trans (min_le_left _ _)
  have u : s < w := by
    by_contra! hx
    rw [min_eq_left hx] at x2
    linarith [le_max_left z t]
  rw [min_eq_right u.le] at x3
  rcases le_or_gt (2*w-t) (m+w) with hx|hx
  · have x := k.combine
    rw [min_eq_left hx] at x
    apply p.zero hw ht
    · rw [hy]
      exact max_le ht (by linarith)
    · linarith
  have hy1 : y=w-m := by rw [hy,max_eq_right (by linarith)]
  have f1 := k.firstEq hx
  have f2 := k.forced hx
  have mx : w+n ≤ m := by
    by_contra! q
    linarith [f.left q]
  have ma : -z ≤ m := by linarith [j.value]
  have na : -z ≤ n := by
    have q := j.first
    rw [min_eq_left ma] at q
    linarith
  have y1 : y ≤ z := by linarith
  refine p.positive ht y1 (by linarith) ?_
  have b : H w z t ≤ 2*τ*w-c*z-t-Δ := by
    unfold H
    apply max_le _ le_rfl
    unfold U τ c
    linarith
  linarith

#print axioms Price.cost

end ThreeCubesResearch.IX.Wide
