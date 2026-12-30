import Dec29ICNGridOrder

/-! Propagation preserves integral coefficients in the designated order. -/

namespace ThreeCubesResearch.ICN.FullGrid.Row.Integral
variable {F : Type*} [Field F] [CharZero F] {K : World F} {D : Row K}
variable {S : Subring F} (h : D.Integral S)
include h

omit [CharZero F] in
theorem getX2 (v j : F) (hj : j ∈ S) (hu : D.U*v ∈ S) (hd : D.divs j*v ∈ S) :
    3*D.x^2*v ∈ S := by
  rw [D.divsX j,add_mul,mul_assoc (K.adj D.A*K.adj D.U),mul_comm D.U,mul_assoc _ D.U v]
  have ha := h.adj h.ha
  have hh := h.adj h.hu
  have hn := S.mul_mem h.ha ha
  have ht := h.ht
  have hx := h.hx
  have hA := h.ha
  have hU := h.bar h.hu
  unfold World.N
  repeat' first | assumption | exact two_mem S |
    apply S.add_mem | apply S.sub_mem | apply S.mul_mem

theorem getV : D.V ∈ S := by
  obtain ⟨a,ha,ea⟩ := h.cross
  have nonzero : 1-K.w ≠ 0 := by
    intro he
    have t := K.cyc
    rw [← sub_eq_zero.mp he] at t
    norm_num at t
  have hu : D.U*D.V ∈ S := by
    have eq : D.U*D.V = K.r (K.r (D.A*D.B))-a := by
      apply mul_left_cancel₀ nonzero
      linear_combination ea-D.UV
    rw [eq]
    exact S.sub_mem (h.rot (h.rot (S.mul_mem h.ha h.hb))) ha
  have h2 : 3*(D.x+D.y)*D.V ∈ S := by
    rw [← D.nc]
    have eq : K.N D.C*D.V = D.C*K.r D.C*(K.r (K.r D.C)*D.V) := by
      unfold World.N World.adj
      ring
    rw [eq,D.CV]
    exact S.mul_mem (S.mul_mem h.hc (h.rot h.hc)) (S.mul_mem (S.pow_mem h.hw _)
      (S.sub_mem (h.adj h.hu) (S.mul_mem h.ha (h.bar h.hu))))
  have hd : D.divs 1*D.V ∈ S := by
    rw [D.divsV]
    exact S.mul_mem (S.mul_mem (S.pow_mem h.hw _) (h.rot h.hc))
      (S.sub_mem (h.adj h.hb) (S.mul_mem h.ha h.hc))
  exact clear S D.V D.x (D.x+D.y) D.U h.hx h.primeV h.localU hu h2
    (h.getX2 _ _ S.one_mem hu hd)

omit [CharZero F] in
theorem getW : D.W ∈ S := by
  have hu : D.U*D.W ∈ S := by
    rw [D.UW]
    exact S.sub_mem (h.rot (S.mul_mem h.ha h.hc))
      (S.mul_mem (S.mul_mem (S.sub_mem S.one_mem h.hw) h.hb) (h.rot (h.rot h.hb)))
  have h2 : 3*(D.x+D.z)*D.W ∈ S := by
    rw [← D.nb]
    have eq : 3*K.N D.B*D.W =
        3*D.B*K.r (K.r D.B)*(K.r D.B*D.W) := by
      unfold World.N World.adj
      ring
    rw [eq,D.BW]
    exact S.mul_mem (S.mul_mem (S.mul_mem (three_mem S) h.hb) (h.rot (h.rot h.hb)))
      (S.sub_mem (h.adj h.hu) (S.mul_mem (S.mul_mem h.hw h.ha) (h.bar h.hu)))
  have hd : D.divs (K.w^2)*D.W ∈ S := by
    rw [D.divsW]
    exact S.mul_mem (h.rot (h.rot h.hb)) (S.sub_mem (h.adj h.hc)
      (S.mul_mem (S.mul_mem (three_mem S) h.ha) h.hb))
  exact clear S D.W D.x (D.x+D.z) D.U h.hx h.primeW h.localU hu h2
    (h.getX2 _ _ (S.pow_mem h.hw _) hu hd)

theorem complete :
    D.V ∈ S ∧ D.W ∈ S ∧
    D.B*(D.V*K.c D.V) = D.t-D.y ∧ K.N D.V = D.x+K.w*D.z ∧
    D.C*(D.W*K.c D.W) = 3*(D.t-D.z) ∧ K.N D.W = 3*K.w^2*(D.x+K.w^2*D.y) :=
  ⟨h.getV,h.getW,D.normV,D.NV,D.normW,D.NW⟩

#print axioms complete
end ThreeCubesResearch.ICN.FullGrid.Row.Integral
