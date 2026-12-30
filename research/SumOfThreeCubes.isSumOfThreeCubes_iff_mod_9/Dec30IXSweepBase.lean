import Dec30IXSweepScale

/-! The first lower bound on the shared archimedean value for the second and third coefficient alternatives. -/
namespace ThreeCubesResearch.IX.Sweep

set_option maxHeartbeats 6000000

variable {x : Node}

theorem twoBase (h : Core x) (k : Second x) : 83/1000 < x.l := by
  obtain ⟨wl,wh,zl,tl,sl,sh,spl,rl,rpl,gl,yl,el,epl,
    price,den,leftp,rightp,uh,uph,up0,vph,rres,gup,gvp,uv,lres,gv,apex,
    cross,est,lcol,rcol⟩ := h
  obtain ⟨sw,rr,cost⟩ := k
  by_contra! bad
  simp only [Node.A, Node.V, η, a, L, σ, c, U, ξ, gain, κ, W] at *
  rcases cross with c1 | c2
  · linarith only [tl, epl, price, den, leftp, rightp, uph, sw, cost, bad, c1]
  · linarith only [tl, sl, el, epl, price, den, leftp, rightp, uh, vph, sw, cost, bad, c2]

#print axioms twoBase

theorem threeBase (h : Core x) (k : Third x) : 83/1000 < x.l := by
  obtain ⟨wl,wh,zl,tl,sl,sh,spl,rl,rpl,gl,yl,el,epl,
    price,den,leftp,rightp,uh,uph,up0,vph,rres,gup,gvp,uv,lres,gv,apex,
    cross,est,lcol,rcol⟩ := h
  obtain ⟨sw,rr,cost,splitK⟩ := k
  by_contra! bad
  simp only [Node.A, Node.V, η, a, L, σ, c, U, ξ, gain, κ, W] at *
  rcases cross with c1 | c2
  · rcases lcol with lc1 | lc2
    · linarith only [zl, tl, sh, rpl, el, epl, price, den, rightp, uph, rr, cost, bad, c1, lc1]
    · linarith only [zl, tl, sh, rpl, el, epl, price, den, rightp, uph, rr, cost, bad, c1, lc2]
  · rcases rcol with rc1 | rc2
    · linarith only [zl, sh, rl, el, epl, price, den, rightp, uh, vph, sw, rr, cost, bad, c2, rc1]
    · rcases lcol with lc1 | lc2
      · linarith only [tl, sh, el, epl, price, den, rightp, uh, vph, gv, rr, cost, bad, c2, lc1, rc2]
      · linarith only [tl, sh, el, epl, price, den, rightp, uh, vph, gv, rr, cost, bad, c2, lc2, rc2]

#print axioms threeBase

end ThreeCubesResearch.IX.Sweep
