import Dec30QCFluxHeightBound

/-! A uniformly accurate integral pair that misses any prescribed rational slope. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {T b : ℕ} {z y : ℚ}

structure Pair (a : ℚ) (u : S) (d L : ℕ) (H : ℚ) (P Q : Poly) : Prop where
  dp : P.natDegree ≤ d
  dq : Q.natDegree ≤ d
  ip : Whole P
  iq : Whole Q
  bp : mass 1 P ≤ H
  bq : mass 1 Q ≤ H
  contact : Touch a u L P Q

theorem large (s : Limit l m a (T:ℚ)) (hb : Branch l m a u v w)
    (hz : z≠0) (hz' : (D l m).eval z≠0) (h : 10≤b) (y : ℚ) :
    ∃ P Q : Poly, Pair a u (110*b) (195*b) ((T:ℚ)^(141000*b)) P Q ∧
      P.eval z ≠ y*Q.eval z := by
  have g := s.toRegion
  have hi : 14*(100*b)^2≤140000*b*(100*b+1-99*b) := by
    rw [show 100*b+1-99*b=b+1 by omega]
    nlinarith
  obtain ⟨e,he,P,Q,row,hq⟩ := ready g hb (by omega) (by omega) (by omega) hi
  have eh := row.order g.scale.nonzero hb hq
  obtain ⟨p,q,hj,rfl,rfl⟩ := jets l m P Q
  have hd := row.pos
  have hp := row.contact.constant (by omega) hb.root_zero
  have h₁ := row.contact.cubic hb g.scale.nonzero
  have h₂ : X^(e+99*b-1+1) ∣ E l m (p 0) (q 0) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ e+99*b)]
  obtain ⟨i,hi',hn⟩ := hj.nonvanishing hd row.dp row.dq.le hp hq h₂
    (by omega : 2*e+5 < e+99*b-1+(b+7)) hz hz' y
  have dk : e+5*i≤110*b := by omega
  have hs : 3*e+10*i+2+140000*b≤141000*b := by omega
  have hT := pow_le_pow_right₀ g.one hs
  obtain ⟨dp,dq⟩ := hj.degree hd row.dp row.dq.le i
  obtain ⟨ip,iq⟩ := hj.whole g.scale row.ip row.iq dp dq
  obtain ⟨bp,bq⟩ := row.size g
  obtain ⟨gp,gq⟩ := hj.growth s hd row.dp row.dq.le bp bq i
  have hc : Touch a u (e+99*b-i) (p i) (q i) :=
    hj.contact g.scale hb row.contact i
  exact ⟨_,_,⟨(clearRow_dg a i dp).trans dk,(clearRow_dg a i dq).trans dk,ip,iq,
    (clearRow_bound g _ gp).trans hT,(clearRow_bound g _ gq).trans hT,
    (hc.mono (show 195*b≤e+99*b-i by omega)).scale _⟩,cleared_ne g hn⟩

#print axioms large

end
end Flux

end ThreeCubesResearch.QC
