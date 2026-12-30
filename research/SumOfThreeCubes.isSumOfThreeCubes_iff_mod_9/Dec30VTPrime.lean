import Dec30VTForm

/-! Coprimality of the first two entries and the factors of the third. -/
namespace ThreeCubesResearch.VT.Chart

open NX.Toric

set_option maxHeartbeats 1800000

variable {n U V x : ℤ} {p : Chart n}

structure Ready (p : Chart n) (U V : ℤ) : Prop where
  uv : IsCoprime U (p.l*p.a*p.b*V)
  vn : IsCoprime n V
  non : V ≠ 0

theorem of_norm (q : p.Q U V=1) (nv : IsCoprime n V) (v : V≠0) : p.Ready U V := by
  refine ⟨⟨U-2*p.s*p.b*V,V,?_⟩,nv,v⟩
  unfold Q at q
  linear_combination q

theorem of_pell (q : x^2-p.disc*V^2=1) (nv : IsCoprime n V) (v : V≠0) :
    p.Ready (p.shift x V) V :=
  of_norm ((p.norm x V).trans q) nv v

namespace Ready

variable (h : p.Ready U V)

include h

theorem factors : IsCoprime U p.l ∧ IsCoprime U p.a ∧ IsCoprime U p.b ∧ IsCoprime U V := by
  have i := h.uv.of_mul_right_left
  exact ⟨i.of_mul_right_left.of_mul_right_left,i.of_mul_right_left.of_mul_right_right,
    i.of_mul_right_right,h.uv.of_mul_right_right⟩

theorem Uprivate : IsCoprime U p.k ∧ IsCoprime U (p.W U V) := by
  obtain ⟨l,a,_,v⟩ := h.factors
  have s : IsCoprime U (4*p.s) := l.pow_right.of_isCoprime_of_dvd_right p.turn
  refine ⟨l.of_isCoprime_of_dvd_right p.mult,?_⟩
  simpa only [W,one_mul,add_comm] using ((s.mul_right a).mul_right v).add_mul_right_right 1

theorem Wprivate : IsCoprime (p.W U V) p.k ∧ IsCoprime (p.W U V) p.a ∧
    IsCoprime (p.W U V) V := by
  obtain ⟨l,a,_,v⟩ := h.factors
  have s : IsCoprime U (4*p.s) := l.pow_right.of_isCoprime_of_dvd_right p.turn
  have e : IsCoprime (p.W U V) (4*p.s*p.a*V) := by
    simpa only [W,one_mul] using ((s.mul_right a).mul_right v).add_mul_right_left 1
  exact ⟨e.of_mul_right_left.of_mul_right_left.of_isCoprime_of_dvd_right p.back,
    e.of_mul_right_left.of_mul_right_right,
    e.of_mul_right_right⟩

theorem Pprivate : IsCoprime (p.P U V) p.b ∧ IsCoprime (p.P U V) V ∧
    IsCoprime (p.P U V) (p.W U V) := by
  obtain ⟨_,_,b,v⟩ := h.factors
  obtain ⟨_,a,w⟩ := h.Wprivate
  refine ⟨?_,?_,?_⟩
  · rw [show p.P U V=n*U+(-p.a*V)*p.b by unfold P;ring]
    exact (p.base.mul_left b).add_mul_right_left _
  · rw [show p.P U V=n*U+(-p.a*p.b)*V by unfold P;ring]
    exact (h.vn.mul_left v).add_mul_right_left _
  rw [show p.P U V= -(p.a^2*V)+n*p.W U V by linear_combination -(p.linear U V)]
  exact (a.pow_right.mul_right w).symm.neg_left.add_mul_right_left _

theorem coprime : IsCoprime (p.A U V) (p.B U V) := by
  obtain ⟨_,_,bu,vu⟩ := h.factors
  obtain ⟨bp,vp,wp⟩ := h.Pprivate
  exact ((bp.pow_right.mul_right vp).mul_right wp.pow_right).mul_left
    (((bu.pow_right.mul_right vu).mul_right h.Uprivate.2.pow_right).pow_left)

theorem primitive : Primitive (p.A U V) (p.B U V) (p.C U V) := by
  obtain ⟨i,j,e⟩ := h.coprime
  exact ⟨i,j,0,by simpa only [zero_mul,add_zero] using e⟩

omit h in
private theorem nz {a b : ℤ} (i : IsCoprime a b) (j : 1 < |b|) : a≠0 := by
  intro e
  obtain ⟨x,y,h⟩ := i
  rw [e,mul_zero,zero_add] at h
  have r : b∣1 := ⟨y,by rw [mul_comm,h]⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one r) with i|i <;> simp [i] at j

theorem nonzero : p.D U V ≠ 0 := by
  have bk : p.b ≠ 0 := by intro e; have := p.big; simp [e] at this
  have kk : p.k ≠ 0 := by intro e; have := p.large; simp [e] at this
  have u := nz h.Uprivate.1 p.large
  have w := nz h.Wprivate.1 p.large
  have a := nz h.Pprivate.1 p.big
  have v := h.non
  unfold D
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero kk bk) a) v) u) w

#print axioms coprime
#print axioms nonzero
end Ready

end ThreeCubesResearch.VT.Chart
