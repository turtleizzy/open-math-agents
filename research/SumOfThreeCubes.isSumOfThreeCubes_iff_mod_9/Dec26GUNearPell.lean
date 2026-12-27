import Dec26GUNearSeed

/-! A large unit puts the initial evaluation on the negative side of
the threshold. The one-variable argument then supplies either sign. -/
namespace ThreeCubesResearch.GUNear
variable {M x y z C s D R a v H i K : ℤ}

theorem large (hm : 0<M) (B : ℤ) :
    ∃ a v : ℤ, B<a ∧ 0<a ∧ 0<v ∧ (1+107*a)^2-321*v^2=1 ∧ 2*M∣a ∧ 2*M∣v := by
  have ns : ¬IsSquare (321:ℤ) := by
    rintro ⟨u,hu⟩
    by_cases e : -17≤u ∧ u≤17
    · nlinarith
    rcases lt_or_ge u (-17) with h|h
    · nlinarith [show u≤ -18 by omega]
    nlinarith [show 18≤u by omega]
  obtain ⟨u,v,un,hv,hp,hu,⟨k,hk⟩,⟨l,hl⟩⟩ :=
    CubicGapPell.large_solution (by decide) ns (show 0<107*(2*M) by positivity)
      (107*(|B|+2))
  let a := 2*M*k
  have ha : u=1+107*a := by unfold a;linear_combination hk
  rw [ha] at un
  have := le_abs_self B
  have := abs_nonneg B
  exact ⟨a,v,by omega,by omega,hp,un,⟨k,rfl⟩,⟨107*l,by linear_combination hl⟩⟩

theorem Seed.initial (h : Seed M x y z C s D R) (hk : 1≤K)
    (ha : 0<a) (hv : 0<v) : a≤(h.axis ha hv).val K := by
  let g := h.axis ha hv
  have hc : a≤g.c := by
    change a≤ s+a*Y s R+3*v*D
    nlinarith [h.sum_pos,h.diff_pos,h.y_pos]
  change a≤g.val K
  unfold Quad.val
  have p := mul_nonneg g.ha.le (sq_nonneg K)
  have q := mul_nonneg g.hb (show 0≤K by omega)
  linarith

theorem Seed.near (h : Seed M x y z C s D R) (hh : 0<H)
    (hi : i= -4*H ∨ i=4*H) :
    ∃ S W T : ℤ, 0<W ∧ Track M x y z C S W T ∧
      Close C (gain h.residual C) H i S T := by
  let K := 200*C+H
  have hc := h.form_pos
  have hk : 1≤K := by unfold K;omega
  obtain ⟨a,v,lo,ha,hv,unit,da,dv⟩ := large h.mod_pos (4*h.residual.val K^3+4*H)
  have init : 4*h.residual.val K^3-C*(h.axis ha hv).val K< i := by
    have hr := h.initial hk ha hv
    have l : a≤C*(h.axis ha hv).val K := by nlinarith
    omega
  obtain ⟨t,ht,e⟩ := close hc hh (le_refl K) hi init
  obtain ⟨W,hW,hw⟩ := h.trajectory ha hv unit da dv t (by omega)
  exact ⟨_,W,_,hW,hw,e⟩

#print axioms Seed.near
end ThreeCubesResearch.GUNear
