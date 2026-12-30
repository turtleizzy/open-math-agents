import Dec29ICNGridMinor

/-! The mixed product involving the three nonreal factors. -/

namespace ThreeCubesResearch.ICN.FullGrid.Row
variable {F : Type*} [Field F] {K : World F} (D : Row K)

theorem conjNU : K.N (K.c D.U) = D.y+K.w^2*D.z := by
  have h := congrArg K.c D.nu
  unfold World.N at h ⊢
  rw [map_mul,K.cadj,map_add,D.cy,map_mul,K.cw,D.cz] at h
  exact h

theorem corner :
    K.c D.U * K.r D.V * K.r (K.r D.W) =
      K.w*(D.x+K.w^2*D.y+K.w*D.z-D.t) := by
  have hv := congrArg K.r D.CV
  unfold World.adj at hv
  rw [map_mul,K.rrr,map_mul,map_pow,K.rw',map_sub,map_mul,K.rrr,map_mul] at hv
  have hw := congrArg (fun y => K.r (K.r y)) D.BW
  unfold World.adj at hw
  simp only [map_mul,map_sub,K.rrr,K.rw'] at hw
  have e := congrArg K.r D.link
  rw [map_mul,map_mul,map_sub,D.rt,D.rx] at e
  have e' := congrArg (fun y => K.r (K.r y)) D.link
  simp only [map_mul,map_sub,D.rt,D.rx,K.rw'] at e'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.a₀ D.b₀) D.c₀)
  calc
    _ = D.A*K.c D.U*(D.C*K.r D.V)*(D.B*K.r (K.r D.W)) := by ring
    _ = K.w^2*((D.A*(D.U*K.c D.U))*(K.N D.U-
          K.w*(K.r (K.r D.A)*(K.r (K.r D.U)*K.r (K.r (K.c D.U))))-
          K.r D.A*(K.r D.U*K.r (K.c D.U))) +
          K.w*(K.N D.A)*(K.N (K.c D.U))) := by
      rw [hv,hw]
      unfold World.N World.adj
      ring
    _ = _ := by
      rw [D.link,D.nu,e',e,D.na,D.conjNU,D.abc]
      linear_combination
        -K.w*((D.t-D.x)*(D.t-D.x-D.y-D.z)+
          (K.w^2-K.w)*(D.t*(D.t-D.x)-D.z*(D.y+D.z)))*K.cyc

theorem corner_conj :
    D.U * K.r (K.r (K.c D.V)) * K.r (K.c D.W) =
      K.w^2*(D.x+K.w*D.y+K.w^2*D.z-D.t) := by
  have h := congrArg K.c D.corner
  rw [map_mul,map_mul,K.cc,K.cr,K.crr,map_mul,K.cw,map_sub,map_add,map_add,
      D.cx,map_mul,map_pow,K.cw,← pow_mul,show 2*2=4 by decide,K.w4,D.cy,map_mul,
      K.cw,D.cz,D.ct] at h
  exact h

#print axioms corner
#print axioms corner_conj
end ThreeCubesResearch.ICN.FullGrid.Row
