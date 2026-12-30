import Dec30IXSweepScale

/-! The angle condition with b = 83/1000 forces a larger shared value. -/
namespace ThreeCubesResearch.IX.Sweep

set_option maxHeartbeats 6000000

variable {x : Node}

theorem twoStep (h : Core x) (k : Second x)
    (f : Interval x (83/1000)) (hq : x.q ≤ 0) : False := by
  obtain ⟨wl,wh,zl,tl,sl,sh,spl,rl,rpl,gl,yl,el,epl,
    price,den,leftp,rightp,uh,uph,up0,vph,rres,gup,gvp,uv,lres,gv,apex,
    cross,est,lcol,rcol⟩ := h
  obtain ⟨sw,rr,cost⟩ := k
  obtain ⟨jl,ub,vb,angle⟩ := f
  simp only [Node.B, Node.A, Node.V, η, a, L, σ, c, U, ξ, gain, κ, W] at *
  rcases cross with c1 | c2
  · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
    · linarith only [zl, sl, gl, el, price, den, leftp, cost, ub, vb, hq, c1, a1]
    · linarith only [zl, sh, rl, gl, el, price, den, leftp, lres, cost, ub, vb, hq, c1, a3]
    · linarith only [zl, sl, gl, el, den, leftp, cost, ub, vb, hq, c1, a4]
  · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
    · linarith only [sl, gl, el, price, den, leftp, rightp, uh, vph, sw, cost, vb, hq, c2, a2]
    · linarith only [sl, gl, el, price, den, leftp, rightp, uh, vph, rres, sw, rr, cost, vb, hq, c2, a3]
    · rcases est with est1 | est2
      · linarith only [sl, el, den, leftp, rightp, uh, vph, sw, rr, cost, jl, vb, hq, c2, est1, a4]
      · linarith only [sl, el, leftp, rightp, uh, vph, apex, sw, rr, cost, ub, vb, hq, c2, est2, a4]

#print axioms twoStep

theorem threeStep (h : Core x) (k : Third x)
    (f : Interval x (83/1000)) (hq : x.q ≤ 0) : 117/1000 < x.l := by
  obtain ⟨wl,wh,zl,tl,sl,sh,spl,rl,rpl,gl,yl,el,epl,
    price,den,leftp,rightp,uh,uph,up0,vph,rres,gup,gvp,uv,lres,gv,apex,
    cross,est,lcol,rcol⟩ := h
  obtain ⟨sw,rr,cost,splitK⟩ := k
  by_contra! bad
  obtain ⟨jl,ub,vb,angle⟩ := f
  simp only [Node.B, Node.A, Node.V, η, a, L, σ, c, U, ξ, gain, κ, W] at *
  rcases cross with c1 | c2
  · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
    · rcases lcol with lc1 | lc2
      · linarith only [zl, sh, rpl, gl, el, epl, price, den, rightp, vph, rr, cost, bad, ub, hq, c1, lc1, a1]
      · linarith only [zl, sh, rpl, gl, el, epl, price, den, rightp, vph, rr, cost, bad, ub, hq, c1, lc2, a1]
    · rcases lcol with lc1 | lc2
      · linarith only [zl, sh, rpl, gl, el, epl, price, den, leftp, rightp, vph, lres, rr, cost, ub, hq, c1, lc1, a3]
      · linarith only [zl, sh, rpl, gl, el, epl, price, den, leftp, rightp, vph, lres, rr, cost, ub, hq, c1, lc2, a3]
    · rcases est with est1 | est2
      · linarith only [zl, sh, rl, rpl, el, epl, price, den, vph, gvp, rr, cost, ub, vb, hq, c1, est1, a4]
      · rcases lcol with lc1 | lc2
        · linarith only [zl, sh, rpl, el, epl, price, den, rightp, vph, rr, cost, bad, ub, hq, c1, est2, lc1, a4]
        · linarith only [zl, sh, rpl, el, epl, price, den, rightp, vph, rr, cost, bad, ub, hq, c1, est2, lc2, a4]
  · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
    · rcases est with est1 | est2
      · linarith only [zl, sh, rl, rpl, el, epl, price, den, rightp, uh, vph, rr, cost, ub, vb, hq, c2, est1, a2]
      · rcases lcol with lc1 | lc2
        · linarith only [zl, sh, rpl, el, epl, price, den, uh, vph, rr, cost, bad, ub, vb, hq, c2, est2, lc1, a2]
        · linarith only [zl, sh, rpl, el, epl, price, den, uh, vph, rr, cost, bad, ub, vb, hq, c2, est2, lc2, a2]
    · linarith only [zl, sh, rl, rpl, el, epl, price, den, rightp, uh, vph, rres, gup, rr, cost, vb, hq, c2, a3]
    · rcases est with est1 | est2
      · rcases rcol with rc1 | rc2
        · linarith only [zl, rl, yl, el, epl, price, den, uh, vph, rres, gvp, rr, cost, vb, hq, c2, est1, rc1, a4]
        · rcases lcol with lc1 | lc2
          · linarith only [sh, yl, el, price, den, uh, vph, gv, rr, cost, jl, vb, hq, c2, est1, lc1, rc2, a4]
          · linarith only [sh, yl, el, price, den, uh, vph, gv, rr, cost, jl, vb, hq, c2, est1, lc2, rc2, a4]
      · rcases splitK with ⟨ka,kb⟩ | ⟨ka,kb,kc⟩
        · linarith only [zl, sh, rl, el, epl, price, den, uh, vph, rres, rr, cost, bad, vb, hq, c2, est2, kb, a4]
        · rcases lcol with lc1 | lc2
          · linarith only [sh, el, rightp, uh, vph, uv, apex, rr, cost, ub, vb, hq, c2, est2, lc1, kb, a4]
          · linarith only [sh, el, rightp, uh, vph, uv, apex, rr, cost, ub, vb, hq, c2, est2, lc2, kb, a4]

#print axioms threeStep

end ThreeCubesResearch.IX.Sweep
