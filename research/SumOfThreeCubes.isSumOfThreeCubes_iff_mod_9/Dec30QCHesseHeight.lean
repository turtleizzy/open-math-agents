import Dec30QCHesseNear
import Dec30QCHesseFar

/-! Uniform linear bounds on both primitive integral inputs for a nontrivial return. -/
namespace ThreeCubesResearch.QC

namespace Hesse

variable {n p q k : ℤ}

theorem height {C : ℤ} (he : Level n p q k) (hn : n ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) (hc : IsCoprime p q)
    (hv : n+q^3 ≠ 0) (hr : Return n p q k)
    (hC : 0 < C) (hd : det n p q k ∣ C*F n p q k) :
    |p| ≤ 332*C+164*|n| ∧ |q| ≤ 166*C+82*|n| := by
  rcases le_total |p| (2*|q|) with h|h
  · have hb := near_bound he hn hp hq hk hC h hd
    exact ⟨by omega,hb⟩
  · have hp' := far_bound he hn hp hq hc hv h hr
    have := abs_nonneg n
    omega

theorem uniform (he : Level n p q k) (hn : n ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) (hc : IsCoprime p q)
    (hv : n+q^3 ≠ 0) (hr : Return n p q k) :
    |p| ≤ 509952+164*|n| ∧ |q| ≤ 254976+82*|n| :=
  height he hn hp hq hk hc hv hr (by decide) (quartic he hc hr)

theorem normalized (he : Level n p q k) (h8 : ¬8∣n)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) (hc : IsCoprime p q)
    (hv : n+q^3 ≠ 0) (hr : Return n p q k) :
    |p| ≤ 3984+164*|n| ∧ |q| ≤ 1992+82*|n| :=
  height he (by intro h;exact h8 (by rw [h];exact dvd_zero _))
    hp hq hk hc hv hr (by decide) (small_quartic he hc h8 hr)

theorem odd (he : Level n p q k) (hn : n ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) (hc : IsCoprime p q)
    (ho : IsCoprime 2 q) (hv : n+q^3 ≠ 0) (hr : Return n p q k) :
    |p| ≤ 996+164*|n| ∧ |q| ≤ 498+82*|n| :=
  height he hn hp hq hk hc hv hr (by decide) (odd_quartic he hc ho hr)

#print axioms height
#print axioms uniform
#print axioms normalized
#print axioms odd

end Hesse

end ThreeCubesResearch.QC
