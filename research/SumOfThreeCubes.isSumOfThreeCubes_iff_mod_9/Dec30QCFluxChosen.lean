import Dec30QCFluxPoint

/-! A hypothetical large plane coefficient produces a short row with exact specialization. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

variable (s : Point l m n c k p q t (T:ℚ)) (g : Huge (T:ℚ) |k|)
include s g

theorem Point.low (f : Envelope l m a r (T:ℚ))
    (hb : Branch l m a u v w) : |q| < |k| ^600 := by
  by_contra! h
  obtain ⟨b,hl,hn,hu⟩ := g.high_range h
  obtain ⟨P,Q,e,he⟩ := large f.toLimit hb (div_ne_zero s.cn g.ne)
    (f.nonzero g (s.z_high g)) hl (p/q)
  have h₁ := s.approx g f.toRegion hb e.contact e.bp e.bq
  have h₂ := g.high_err hl hn hu h₁
  exact h₂.not_ge (discrete e.ip e.iq e.dp e.dq s.ci s.ki g.ne s.pi s.q_mem (s.qne g) he)

omit s g in
structure Short (N k c p q : ℚ) (P Q : Poly) (d : ℕ) : Prop where
  dp : P.natDegree ≤ d
  dq : Q.natDegree < d
  ip : Whole P
  iq : Whole Q
  bp : mass 1 P ≤ N^5100000
  bq : mass 1 Q ≤ N^5100000
  pz : P.eval 0=0
  qn : Q.eval 0≠0
  cost : |k| ^d ≤ |q| * N^6000000
  hit : P.eval (c/k)=p/q*Q.eval (c/k)

theorem Point.choose (f : Envelope l m a r (T:ℚ)) :
    ∃ P Q d, Short (T:ℚ) k c p q P Q d := by
  obtain ⟨u,v,w,hb⟩ := f.scale.branch
  obtain ⟨h,hh,hh',e₁,e₂⟩ := g.low_range s.q_abs (s.low g f hb)
  have h₁ : 14*h^2 ≤ 5040000*(h+1-h) := by
    rw [show h+1-h=1 by omega]
    nlinarith
  obtain ⟨d,hd,P,Q,row,hn⟩ := ready f.toRegion hb hh le_rfl hh h₁
  obtain ⟨b₁,b₂⟩ := row.size f.toRegion
  have b₀ := pow_le_pow_right₀ f.one (show d+5040000≤5100000 by omega)
  have bp := b₁.trans b₀
  have bq := b₂.trans b₀
  refine ⟨P,Q,d,row.dp,row.dq,row.ip,row.iq,bp,bq,
    row.contact.constant (by omega) hb.root_zero,hn,
    (pow_le_pow_right₀ g.one.le hd).trans e₁,?_⟩
  by_contra he
  have hh := s.approx g f.toRegion hb row.contact bp bq
  exact (g.low_err s.q_abs hd hh' e₁ e₂ hh).not_ge
    (sharp row.ip row.iq row.dp row.dq s.ci s.ki g.ne s.pi s.ti s.qt (s.qne g) he)

#print axioms Point.low
#print axioms Point.choose


end
end Flux

end ThreeCubesResearch.QC
