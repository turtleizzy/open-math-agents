import Dec26GUFlexShell

/-! Integral points on both sides of the quarter-cube with arbitrary
prescribed triple of classes, the first a unit modulo twice the
modulus. -/
namespace ThreeCubesResearch.GUFlex.Moving

variable {a A M x y z s X W : ℤ}

private theorem opposite {c q r t e f : ℤ} (hq : q<0)
    (he : c*e=3*r*q) (hf : c*f=3*t*q) (neg : r*t<0) : e*f<0 := by
  have h : c^2*(e*f)<0 := by
    rw [show c^2*(e*f)=c*e*(c*f) by ring,he,hf,show 3*r*q*(3*t*q)=9*q^2*(r*t) by ring]
    have nq := hq.ne
    exact mul_neg_of_pos_of_neg (by positivity) neg
  exact neg_of_mul_neg_right h (sq_nonneg _)

theorem paired (p : Start a A M x y z s X W) (ha : a≤ -4) (hn : A≠0)
    (hm : 0<M) (hs : 0<s) (hq : V a X W<0) :
    ∃ G : ℤ, 0<G ∧ ∀ H : ℤ, 0≤H →
      ∃ r m t l : ℤ, Band M x y z G H r m ∧ Band M x y z G H t l ∧
        (4*m-r^3)*(4*l-t^3)<0 := by
  have hp := (coeff_pos ha).1
  have hr : 0<S a X W := by rw [p.axis];positivity
  have hc := scale_pos ha hr
  let C := scale a X W
  let q := V a X W
  let G := width A C q
  have pp : 0<period a A M := by unfold period;positivity
  refine ⟨G,width_pos hn hc hq,fun H hh => ?_⟩
  obtain ⟨u,v,hu,hv,_,hsu,du,dv⟩ := CubicGapPell.large_solution
    (radicand ha).1 (radicand ha).2 pp (max |K a X W| (C*(P a*A^2*(H+G))))
  obtain ⟨hv₁,hv₂⟩ := max_lt_iff.mp hv
  obtain ⟨⟨s₁,s₂⟩,⟨k₁,k₂⟩,neg⟩ := sizes ha hr hq hu hv₁ hsu
  obtain ⟨r,f⟩ := move p du dv
  obtain ⟨t,g⟩ := move p du (dvd_neg.mpr dv)
  have hv' : u^2-D a*(-v)^2=1 := by rw [neg_sq];exact hu
  obtain ⟨m,br,er⟩ := shell f hn hc ha hq (preserve hu X W) s₁ k₁ hh hv₂
  obtain ⟨l,bt,et⟩ := shell g hn hc ha hq (preserve hv' X W) s₂ k₂ hh hv₂
  exact ⟨r,m,t,l,br,bt,opposite hq er et neg⟩

theorem prescribed (hm : 0<M) (cp : IsCoprime x (2*M)) (y z : ℤ) :
    ∃ G : ℤ, 0<G ∧ ∀ H : ℤ, 0≤H →
      ∃ r m t l : ℤ, Band M x y z G H r m ∧ Band M x y z G H t l ∧
        (4*m-r^3)*(4*l-t^3)<0 := by
  have ha : -108*M ≤ -4 := by omega
  obtain ⟨A,s,X,W,hn,p⟩ := start hm cp y z
  obtain ⟨t,Z,w,r,hs,hq⟩ := enter p ha hn hm
  exact paired r ha hn hm hs hq

#print axioms prescribed
end ThreeCubesResearch.GUFlex.Moving
