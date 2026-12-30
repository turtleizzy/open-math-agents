import Dec30IXSweepScale

/-! The two possible denominator contents at the start of the interval with b = 117/1000. -/
namespace ThreeCubesResearch.IX.Sweep

set_option maxHeartbeats 6000000

variable {x : Node}

theorem generalEnd (h : Core x) (k : General x)
    (self : 117/1000 ≤ x.l)
    (f : Interval x (117/1000)) (hq : x.q ≤ 0) : False := by
  obtain ⟨wl,wh,zl,tl,sl,sh,spl,rl,rpl,gl,yl,el,epl,
    price,den,leftp,rightp,uh,uph,up0,vph,rres,gup,gvp,uv,lres,gv,apex,
    cross,est,lcol,rcol⟩ := h
  obtain ⟨ga,gb⟩ := k
  obtain ⟨jl,ub,vb,angle⟩ := f
  simp only [Node.B, Node.A, Node.V, η, a, L, σ, c, U, ξ, gain, κ, W] at *
  rcases cross with c1 | c2
  · rcases gb with gb1 | gb2 | gb3
    · linarith only [wh, sh, jl, ub, hq, c1, gb1]
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · linarith only [self, zl, gl, el, den, apex, ub, vb, hq, c1, gb2, a1]
      · linarith only [self, zl, rl, gl, el, den, lres, apex, ub, vb, hq, c1, gb2, a3]
      · linarith only [self, zl, gl, el, den, apex, ub, vb, hq, c1, gb2, a4]
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · linarith only [zl, rpl, gl, el, epl, price, den, up0, vph, rres, ub, hq, c1, gb3, a1]
      · linarith only [self, zl, rl, gl, el, epl, price, den, up0, vph, lres, ub, hq, c1, gb3, a3]
      · linarith only [wh, zl, rpl, el, epl, vph, rres, ub, hq, c1, gb3, a4]
  · rcases gb with gb1 | gb2 | gb3
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · linarith only [self, sh, gl, price, den, uv, vb, hq, c2, gb1, a2]
      · linarith only [self, sh, rpl, gl, epl, price, den, vph, rres, jl, vb, hq, c2, gb1, a3]
      · linarith only [sh, rpl, gl, el, epl, price, den, uh, vph, rres, uv, gv, vb, hq, c2, gb1, a4]
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · rcases ga with ga1 | ga2
        · linarith only [zl, gl, el, epl, price, den, uh, vph, vb, hq, c2, ga1, gb2, a2]
        · linarith only [self, sh, gl, el, price, den, uh, vb, hq, c2, ga2, gb2, a2]
      · linarith only [self, zl, rpl, gl, el, epl, den, vph, rres, apex, jl, vb, hq, c2, gb2, a3]
      · linarith only [self, zl, rpl, gl, el, epl, den, uh, vph, rres, apex, vb, hq, c2, gb2, a4]
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · linarith only [zl, rpl, gl, el, epl, price, den, uh, vph, rres, ub, vb, hq, c2, gb3, a2]
      · linarith only [self, zl, rpl, gl, el, epl, price, den, uh, vph, rres, vb, hq, c2, gb3, a3]
      · rcases est with est1 | est2
        · linarith only [self, rpl, gl, epl, price, den, vph, rres, gvp, vb, hq, est1, a4]
        · rcases rcol with rc1 | rc2
          · linarith only [zl, yl, el, epl, uh, vph, apex, ub, vb, hq, c2, est2, rc1, gb3, a4]
          · linarith only [zl, el, epl, uh, vph, rres, ub, vb, hq, c2, rc2, gb3, a4]

#print axioms generalEnd

theorem unitEnd (h : Core x) (k : IncomingUnit x)
    (f : Interval x (117/1000)) (hC : Content x) : False := by
  obtain ⟨wl,wh,zl,tl,sl,sh,spl,rl,rpl,gl,yl,el,epl,
    price,den,leftp,rightp,uh,uph,up0,vph,rres,gup,gvp,uv,lres,gv,apex,
    cross,est,lcol,rcol⟩ := h
  obtain ⟨sw,cost,rr⟩ := k
  obtain ⟨jl,ub,vb,angle⟩ := f
  obtain ⟨ql,qh,zbl,rbl,rbh,tr,drop⟩ := hC
  simp only [Node.B, Node.A, Node.V, η, a, L, σ, c, U, ξ, gain, κ, W, ρmax] at *
  rcases cross with c1 | c2
  · rcases drop with dr1 | dr2
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · linarith only [zl, rl, rpl, gl, el, epl, price, den, up0, vph, rres, cost, rr, ub, c1, dr1, a1]
      · linarith only [zl, rl, rpl, gl, el, epl, price, den, leftp, up0, vph, lres, cost, rr, ub, c1, dr1, a3]
      · linarith only [wh, zl, sl, rpl, el, epl, vph, rres, cost, ub, c1, dr1, a4]
    · rcases angle with ⟨a1,a2⟩ | ⟨a1,a3⟩ | a4
      · linarith only [zl, sl, rl, rpl, el, epl, price, den, leftp, uph, vph, cost, rr, rbl, rbh, tr, c1, dr2, a1]
      · linarith only [zl, sl, rl, rpl, el, epl, price, den, leftp, uph, vph, cost, rr, rbl, rbh, tr, c1, dr2, a1]
      · linarith only [wh, zl, sl, rpl, yl, el, epl, rightp, vph, sw, cost, rbl, rbh, tr, c1, dr2, a4]
  · linarith only [wh, zl, sl, rpl, el, epl, uh, vph, cost, c2]

#print axioms unitEnd

end ThreeCubesResearch.IX.Sweep
