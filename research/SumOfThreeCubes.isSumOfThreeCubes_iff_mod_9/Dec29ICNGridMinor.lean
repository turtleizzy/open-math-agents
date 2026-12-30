import Dec29ICNGridLift

/-! The remaining quadratic minors and the three multipliers. -/

namespace ThreeCubesResearch.ICN.FullGrid.Row
variable {F : Type*} [Field F] {K : World F} (D : Row K)

theorem realU : D.U*K.c D.U = K.adj D.A - D.B*D.C := by
  apply mul_left_cancel₀ D.a₀
  rw [D.link]
  have ha := D.na
  unfold World.N at ha
  linear_combination -ha+D.abc

theorem realV : D.V*K.c D.V = K.adj D.B - D.A*D.C := by
  apply mul_left_cancel₀ D.b₀
  rw [D.normV]
  have hb := D.nb
  unfold World.N at hb
  linear_combination -hb+D.abc

theorem realW : D.W*K.c D.W = K.adj D.C - 3*D.A*D.B := by
  apply mul_left_cancel₀ D.c₀
  rw [D.normW]
  have hc := D.nc
  unfold World.N at hc
  linear_combination -hc+3*D.abc

theorem UV : (1-K.w)*(K.r (K.r (D.A*D.B))-D.U*D.V) = D.C*K.r D.C := by
  have rot := congrArg (fun y => K.r (K.r y)) D.abc
  simp only [map_mul,map_sub,map_add,D.rx,D.ry,D.rz,D.rt,K.rw'] at rot
  have hc := D.nc
  unfold World.N World.adj at hc
  apply mul_right_cancel₀ (show K.r (K.r D.C) ≠ 0 by simpa using D.c₀)
  have uv := D.UCV
  rw [map_mul,map_mul]
  linear_combination (1-K.w)*rot - (1-K.w)*uv - hc +
    (D.x+D.y)*(K.w3-K.cyc)

theorem UW : D.U*D.W = K.r (D.A*D.C) - (1-K.w)*D.B*K.r (K.r D.B) := by
  have rot := congrArg K.r D.abc
  simp only [map_mul,map_sub,map_add,D.rx,D.ry,D.rz,D.rt] at rot
  have hb := D.nb
  unfold World.N World.adj at hb
  apply mul_right_cancel₀ (show K.r D.B ≠ 0 by simpa using D.b₀)
  rw [map_mul]
  linear_combination D.UBW - rot + (1-K.w)*hb

theorem VW : K.r D.A * D.V * K.c D.W = K.w^2*D.x+D.y+D.z-D.t := by
  have conj := congrArg K.c D.UBW
  rw [map_mul,map_mul,K.cr,D.cB,map_add,D.cy,map_mul,K.cw,
      map_sub,map_add,D.cx,D.cz,D.ct] at conj
  have rot := congrArg (fun y => K.r (K.r y)) D.abc
  simp only [map_mul,map_sub,map_add,D.rx,D.ry,D.rz,D.rt,K.rw'] at rot
  have hrot : D.x+D.y+D.z-K.w^2*D.t ≠ 0 := by
    rw [show D.x+D.y+D.z-K.w^2*D.t = K.r (K.r D.A)*K.r (K.r D.B)*K.r (K.r D.C)
      from by rw [rot]; ring]
    simp [D.a₀,D.b₀,D.c₀]
  apply mul_left_cancel₀ (mul_ne_zero D.tx hrot)
  calc
    _ = K.N D.A*(D.U*K.r (K.r D.C)*D.V)*(K.c D.U*K.r (K.r D.B)*K.c D.W) := by
      rw [← D.link,show D.x+D.y+D.z-K.w^2*D.t = K.r (K.r D.A)*K.r (K.r D.B)*K.r (K.r D.C)
        from by rw [rot]; ring]
      unfold World.N World.adj
      ring
    _ = _ := by
      rw [D.na,D.UCV,conj]
      have h : (K.w^2)^2+K.w^2+1=0 := by linear_combination K.w4+K.cyc
      linear_combination
        ((D.y+D.z)*(D.x+D.y-D.t)*(D.x+D.z-D.t)+(D.t-D.x)*D.t*D.x)*h - K.w^2*D.ht

def divs (j : F) : F := K.adj (K.c D.U) - j*D.A*D.U

theorem divsV : D.divs 1*D.V = K.w^2*K.r D.C*(K.adj D.B-D.A*D.C) := by
  have h := congrArg K.c D.CV
  rw [map_mul,K.crr,D.cC,map_mul,map_pow,K.cw,←pow_mul,show 2*2=4 by decide,K.w4,
      map_sub,K.cadj,map_mul,D.cA,K.cc] at h
  unfold divs
  rw [← D.realV,one_mul]
  linear_combination -K.w^2*D.V*h -
    D.V*(K.adj (K.c D.U)-D.A*D.U)*K.w3

theorem divsW : D.divs (K.w^2)*D.W = K.r (K.r D.B)*(K.adj D.C-3*D.A*D.B) := by
  have h := congrArg K.c D.BW
  rw [map_mul,K.cr,D.cB,map_sub,K.cadj,map_mul,map_mul,K.cw,D.cA,K.cc] at h
  unfold divs
  rw [← D.realW,← h]
  ring

theorem divsX (j : F) :
    3*D.x^2 = K.adj D.A * K.adj D.U * D.divs j +
      D.U*(j*K.N D.A*K.adj D.U - D.A*K.c D.U*(D.t+2*D.x)) := by
  have h : K.adj D.A * K.adj D.U * K.adj (K.c D.U) = D.t^2+D.t*D.x+D.x^2 := by
    have step : K.adj (D.A*(D.U*K.c D.U)) = K.adj (D.t-D.x) := congrArg K.adj D.link
    simp only [World.adj,map_mul,map_sub,D.rt,D.rx,K.rw'] at step
    unfold World.adj
    linear_combination step + D.t^2*K.w3 - D.t*D.x*K.cyc
  unfold divs World.N
  linear_combination -h + (D.t+2*D.x)*D.link

#print axioms UV
#print axioms UW
#print axioms VW
#print axioms divsV
#print axioms divsW
#print axioms divsX
end ThreeCubesResearch.ICN.FullGrid.Row
