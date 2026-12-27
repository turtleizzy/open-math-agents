import Dec26GUNearMotion

/-! Each triple of residue classes has a representative in the open
region for the two operations. -/
namespace ThreeCubesResearch.GUNear

structure Seed (M x y z C s D R : ℤ) : Prop extends Track M x y z C s D R where
  mod_pos : 0<M
  form_pos : 0<C
  sum_pos : 0<s
  diff_pos : 0<D
  res_pos : 0<R
  y_pos : 0<Y s R
  l_pos : 0<L s D R
  good : L s D R≤10*E s D R

variable {M x y z C s D R a v : ℤ}

private theorem neg (hm : 0<M) (hs : 1000*M≤ s) (_hs' : s<1002*M)
    (_hd : 3200*M≤D) (hd' : D<3202*M) (hr : 1000*M≤R) (hr' : R<1002*M) :
    Q s D R<0 := by
  have hy : 52000*M≤Y s R := by unfold Y;omega
  have l := pow_le_pow_left₀ (show 0≤D by omega) hd'.le 2
  have m := pow_le_pow_left₀ (show 0≤52000*M by positivity) hy 2
  have n := pow_le_pow_left₀ (show 0≤1000*M by positivity) hr 2
  nlinarith [norm s D R,sq_pos_of_pos hm]

private theorem in_class (hm : 0<M) (x k : ℤ) :
    ∃ u : ℤ, 2*k*M≤u ∧ u<(2*k+2)*M ∧ 2*M∣u-x := by
  let m := 2*M
  have hp : 0< m := by unfold m;positivity
  have d := Int.emod_nonneg x hp.ne'
  have f := Int.emod_lt_of_pos x hp
  refine ⟨k*m+x%m,?_,?_,⟨k-x/m,?_⟩⟩
  · unfold m at *
    linarith
  · unfold m at *
    linarith
  have g := Int.emod_add_mul_ediv x m
  unfold m at *
  linear_combination g

theorem start (hm : 0<M) (x y z : ℤ) :
    ∃ C s D R : ℤ, Seed M x y z C s D R := by
  obtain ⟨s,hs,hs',ds⟩ := in_class hm (x+y) 500
  obtain ⟨D,hd,hd',dd⟩ := in_class hm (x-y) 1600
  obtain ⟨R,hr,hr',dr⟩ := in_class hm (z+3*(x+y)) 500
  norm_num at hs hs' hd hd' hr hr'
  have hv := neg hm hs hs' hd hd' hr hr'
  refine ⟨-Q s D R,s,D,R,⟨by ring,ds,dd,dr⟩,hm,by omega,by omega,by omega,
    by omega,?_,?_,?_⟩
  · unfold Y
    omega
  · unfold L E
    omega
  unfold L E
  omega

namespace Seed

def residual (h : Seed M x y z C s D R) : Quad :=
  ⟨52*L s D R*(2*M)^2,(104*E s D R-L s D R)*(2*M),R,
    by have := h.l_pos; have := h.mod_pos; positivity,
    by
      have := h.good
      have := h.l_pos
      have := h.mod_pos
      exact mul_nonneg (by omega) (by omega),
    h.res_pos.le⟩

def axis (h : Seed M x y z C s D R) (ha : 0<a) (hv : 0<v) : Quad :=
  ⟨(156*L s D R+a*(13884*L s D R)+3*v*(780*L s D R))*(2*M)^2,
    (312*E s D R-18*L s D R+a*(27768*E s D R-1872*L s D R)+
      3*v*(1560*E s D R-104*L s D R))*(2*M),
    s+a*Y s R+3*v*D,
    by have := h.l_pos; have := h.mod_pos; positivity,
    by
      have := h.good
      have := h.l_pos
      have h₁ : 0≤312*E s D R-18*L s D R := by omega
      have h₂ : 0≤27768*E s D R-1872*L s D R := by omega
      have h₃ : 0≤1560*E s D R-104*L s D R := by omega
      have := h.mod_pos
      positivity,
    by have := h.sum_pos; have := h.y_pos; have := h.diff_pos; positivity⟩

theorem trajectory (h : Seed M x y z C s D R) (ha : 0<a) (hv : 0<v)
    (unit : (1+107*a)^2-321*v^2=1) (da : 2*M∣a) (dv : 2*M∣v) (t : ℤ) (ht : 0≤t) :
    ∃ D' : ℤ, 0<D' ∧
      Track M x y z C ((h.axis ha hv).val t) D' (h.residual.val t) := by
  let k := 2*M*t
  have hr : h.residual.val t=shiftR s D R k := by unfold Quad.val residual shiftR k;ring
  have hs : (h.axis ha hv).val t=
      pellS (shiftS s D R k) (shiftD s D R k) (shiftR s D R k) a v := by
    rw [pellS,shiftY]
    unfold Quad.val axis shiftS shiftD k
    ring
  rw [hr,hs]
  refine ⟨_,?_,(h.toTrack.advance t).move unit da dv⟩
  change 0<pellD (shiftS s D R k) (shiftD s D R k) (shiftR s D R k) a v
  rw [pellD,shiftY]
  have := h.good
  have := h.l_pos
  have h₂ : 0≤27768*E s D R-1872*L s D R := by omega
  have h₃ : 0≤1560*E s D R-104*L s D R := by omega
  have := h.mod_pos
  have := h.y_pos
  have := h.diff_pos
  unfold shiftD k
  positivity

#print axioms trajectory
end Seed

#print axioms start
end ThreeCubesResearch.GUNear
