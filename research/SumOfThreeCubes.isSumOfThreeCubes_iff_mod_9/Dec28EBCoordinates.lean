import Dec28EBSlope

namespace ThreeCubesResearch.BinaryContact

/-- The contact coordinates before asking for a third cube. -/
def Chart (n x z : ℤ) : Prop :=
  ∃ a b c e d : ℚ, Contact a b c e ∧ (n:ℚ)*(1-d)=a^3+c^3 ∧
    (x:ℚ)=a+d*b ∧ (z:ℚ)=c+d*e

theorem primitive (r : ℚ) : ∃ p q : ℤ, q ≠ 0 ∧ IsCoprime p q ∧ r * q = p := by
  refine ⟨r.num,r.den,by exact_mod_cast r.den_ne_zero,?_,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact r.reduced
  simp

theorem Chart.coordinates {n x z : ℤ} (h : Chart n x z) :
    ∃ (p q : ℤ) (a d : ℚ), q≠0 ∧ IsCoprime p q ∧
      (n:ℚ)*(1-d)*q^6=a^3*(8*(p:ℚ)^6+q^6) ∧
      3*(q:ℚ)^3*x=(3*(q:ℚ)^3+((q:ℚ)^3+4*(p:ℚ)^3)*d)*a ∧
      3*(p:ℚ)*q^2*z=(6*(p:ℚ)^3+(2*(p:ℚ)^3-q^3)*d)*a := by
  obtain ⟨a,b,c,e,d,g,hn,hx,hz⟩ := h
  obtain ⟨r,_,u,v,w⟩ := g.slope
  obtain ⟨p,q,nq,cp,f⟩ := primitive r
  refine ⟨p,q,a,d,nq,cp,?_,?_,?_⟩
  · rw [hn,u,← f]
    ring
  · rw [hx,← f]
    linear_combination (q:ℚ)^3*d*v
  rw [hz,u,← f]
  linear_combination (q:ℚ)^3*d*w

#print axioms Chart.coordinates

end ThreeCubesResearch.BinaryContact
