import Dec30NXPower

/-! A uniform displacement exponent of five thirteenths. -/

namespace ThreeCubesResearch.NX
open Dec27GE MarkedShift

set_option maxHeartbeats 2000000

namespace SplitShift
variable {n M : ℤ}

/-- Arbitrarily large rows of either displacement sign at all powers of M.
The coefficient C is uniform in the requested exponent. -/
theorem quantitative (hn : n ≠ 0) (hm : 0 < M) (hc : Allowed n M) :
    ∃ C : ℤ, 0 < C ∧ ∀ (k : ℕ) (σ Z : ℤ), σ^2=1 →
      ∃ x c H j : ℤ, Z < H ∧ 0 < c ∧ 0 < σ*j ∧
        M^k ∣ j ∧ |j|^13 ≤ C*(M^k)^20*H^5 ∧ Row n x c (H^2-4*j) ∧
        ∃ y z : ℤ, y+z=c ∧ z-y=H ∧ x^3+y^3+z^3=n+3*c*j := by
  obtain ⟨g,b,all⟩ := near hn hm hc
  have hg := lt_of_le_of_lt (abs_nonneg n) b
  refine ⟨8^13*72^5*(36*g)^20,by positivity,fun k σ Z hs => ?_⟩
  obtain ⟨B,x,c,H,j,hz,hb,d,r,h,s⟩ := all k σ (72*g^4*Z) hs
  have pk : 0 < scale g (M^k) := by unfold scale; positivity
  obtain ⟨hh,hc',pp,l⟩ := h.short hg pk hb hs hz
  refine ⟨x,c,H,j,hh,hc',pp,d,?_,r,s⟩
  rwa [show 8^13*72^5*(36*g)^20*(M^k)^20*H^5 =
      8^13*72^5*(scale g (M^k))^20*H^5 by unfold scale; ring]

/-- With trivial precision the exponent is 5 / 13 at every nonzero level. -/
theorem five_thirteenths (hn : n ≠ 0) :
    ∃ C : ℤ, 0 < C ∧ ∀ σ Z : ℤ, σ^2=1 →
      ∃ x c H j : ℤ, Z < H ∧ 0 < c ∧ 0 < σ*j ∧
        |j|^13 ≤ C*H^5 ∧ Row n x c (H^2-4*j) ∧
        ∃ y z : ℤ, y+z=c ∧ z-y=H ∧ x^3+y^3+z^3=n+3*c*j := by
  obtain ⟨C,hc,h⟩ := quantitative hn (by decide : (0:ℤ)<1)
    (fun d => ((by decide : ¬(3:ℤ)∣1) d).elim)
  refine ⟨C,hc,fun σ Z hs => ?_⟩
  simpa using h 0 σ Z hs

#print axioms quantitative
#print axioms five_thirteenths
end SplitShift

end ThreeCubesResearch.NX
