import Dec29ICNGridBase

/-! Propagation of a relative norm lift to the two remaining coordinates. -/

namespace ThreeCubesResearch.ICN.FullGrid.Row
variable {F : Type*} [Field F] {K : World F} (D : Row K)

def V : F := (D.z+K.w^2*(D.x+D.y-D.t)) / (D.U*K.r (K.r D.C))
def W : F := (D.y+K.w*(D.x+D.z-D.t)) / (D.U*K.r D.B)

theorem UCV :
    D.U*K.r (K.r D.C)*D.V = D.z+K.w^2*(D.x+D.y-D.t) :=
  mul_div_cancel₀ _ (mul_ne_zero D.u₀ (by simpa using D.c₀))

theorem UBW :
    D.U*K.r D.B*D.W = D.y+K.w*(D.x+D.z-D.t) :=
  mul_div_cancel₀ _ (mul_ne_zero D.u₀ (by simpa using D.b₀))

theorem CV : K.r (K.r D.C)*D.V = K.w^2*(K.adj D.U - D.A*K.c D.U) := by
  apply mul_left_cancel₀ D.u₀
  rw [← mul_assoc,D.UCV]
  have nu := D.nu
  unfold World.N at nu
  linear_combination -K.w^2*nu + K.w^2*D.link - D.z*K.w3

theorem BW : K.r D.B*D.W = K.adj D.U - K.w*D.A*K.c D.U := by
  apply mul_left_cancel₀ D.u₀
  rw [← mul_assoc,D.UBW]
  have nu := D.nu
  unfold World.N at nu
  linear_combination -nu + K.w*D.link

theorem NV : K.N D.V = D.x+K.w*D.z := by
  apply mul_left_cancel₀ (mul_ne_zero (K.Nne D.u₀) (K.Nne D.c₀))
  have eq := congrArg K.N D.UCV
  rw [K.Nmul,K.Nmul,K.Nr,K.Nr] at eq
  rw [eq,K.marked_norm D.t D.x D.y D.z D.rt D.rx D.ry D.rz D.ht
       (K.w^2) (by rw [map_pow,K.rw']) (by rw [← pow_mul,mul_comm,pow_mul,K.w3,one_pow]),
      K.marked_coord,D.nu,D.nc]
  ring

theorem NW : K.N D.W = 3*K.w^2*(D.x+K.w^2*D.y) := by
  apply mul_left_cancel₀ (mul_ne_zero (K.Nne D.u₀) (K.Nne D.b₀))
  have eq := congrArg K.N D.UBW
  rw [K.Nmul,K.Nmul,K.Nr] at eq
  rw [eq,K.marked_norm D.t D.x D.z D.y D.rt D.rx D.rz D.ry
       (by rw [D.ht]; ring) K.w K.rw' K.w3,
      K.marked_phase,D.nu,D.nb]
  ring

theorem tx : D.t-D.x ≠ 0 := by
  rw [← D.link]
  exact mul_ne_zero D.a₀ (mul_ne_zero D.u₀ (by simpa using D.u₀))

theorem normV : D.B*(D.V*K.c D.V) = D.t-D.y := by
  have conj := congrArg K.c D.UCV
  rw [map_mul,map_mul,K.crr,D.cC,map_add,D.cz,map_mul,map_pow,K.cw,
      ← pow_mul,show 2*2=4 by decide,K.w4,map_sub,map_add,D.cx,D.cy,D.ct] at conj
  apply mul_left_cancel₀ (mul_ne_zero (K.Nne D.c₀) D.tx)
  calc
    _ = (K.c D.U*K.r D.C*K.c D.V)*(D.U*K.r (K.r D.C)*D.V)*(D.A*D.B*D.C) := by
      rw [← D.link]
      unfold World.N World.adj
      ring
    _ = _ := by
      rw [conj,D.UCV,D.abc,K.marked_pair D.t D.x D.y D.z D.ht,D.nc]

theorem normW : D.C*(D.W*K.c D.W) = 3*(D.t-D.z) := by
  have conj := congrArg K.c D.UBW
  rw [map_mul,map_mul,K.cr,D.cB,map_add,D.cy,map_mul,K.cw,
      map_sub,map_add,D.cx,D.cz,D.ct] at conj
  apply mul_left_cancel₀ (mul_ne_zero (K.Nne D.b₀) D.tx)
  calc
    _ = (D.U*K.r D.B*D.W)*(K.c D.U*K.r (K.r D.B)*K.c D.W)*(D.A*D.B*D.C) := by
      rw [← D.link]
      unfold World.N World.adj
      ring
    _ = _ := by
      rw [D.UBW,conj,D.abc,show D.x+D.y+D.z = D.x+D.z+D.y by ring,
        K.marked_pair D.t D.x D.z D.y (by rw [D.ht]; ring),D.nb]
      ring

#print axioms CV
#print axioms BW
#print axioms NV
#print axioms NW
#print axioms normV
#print axioms normW
end ThreeCubesResearch.ICN.FullGrid.Row
