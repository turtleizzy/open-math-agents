import Dec30NXParameter

/-! The prescribed parameter simultaneously supplies the cubic and quadratic congruences. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift

variable {n g C₀ D P B u t a v : ℤ}

theorem Parameter.cubeRoot (h : Parameter n g C₀ D P B u t)
    (hg : IsCoprime B g) : t^3 ≡ -8*n [ZMOD B] ∧ IsCoprime B n := by
  have f : g^3*t ≡ 2*n*P^2 [ZMOD B] := by
    apply cancel (c:=g^9) hg.pow_right
    exact Int.modEq_iff_dvd.mpr ⟨-u*B-n*P^2*C₀,by linear_combination -h.lift⟩
  have d : n^2*P^6 ≡ -(g^9) [ZMOD B] :=
    Int.modEq_iff_dvd.mpr ⟨-C₀,by linear_combination h.den⟩
  have e : IsCoprime B (n^2*P^6) := coprime_mod d hg.pow_right.neg_right
  refine ⟨?_,(coprime_factor e.of_mul_right_left.symm
    (dvd_pow_self _ (by decide : 2≠0))).symm⟩
  apply cancel (c:=g^9) hg.pow_right
  rw [show g^9*t^3=(g^3*t)^3 by ring]
  refine (f.pow 3).trans ?_
  convert d.mul_left (8*n) using 1 <;> ring

theorem Parameter.quadratic (h : Parameter n g C₀ D P B u t)
    (hg : IsCoprime B g) (hp : P=B^3*t^2+3*g*a) :
    B^2 ∣ 9*a^2*t^2+4*g := by
  have e : g^13*(3*a*t) ≡ n*P^3*(C₀*B+2*g^9) [ZMOD B^2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨g^12*B*t^3-u*P,?_⟩
    linear_combination -P*h.lift + g^12*t*hp
  have b : (n*P^3*(C₀*B+2*g^9))^2 ≡ (g^13)^2*(-4*g) [ZMOD B^2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-C₀^2*(C₀*B+3*g^9),?_⟩
    linear_combination (C₀*B+2*g^9)^2*h.den
  have d : 9*a^2*t^2 ≡ -4*g [ZMOD B^2] := by
    apply cancel (c:=(g^13)^2) hg.pow_left.pow_right.pow_right
    rw [show (g^13)^2*(9*a^2*t^2)=(g^13*(3*a*t))^2 by ring]
    exact (e.pow 2).trans b
  simpa only [neg_mul,sub_neg_eq_add] using d.symm.dvd

theorem Parameter.finish (h : Parameter n g C₀ D P B u t)
    (hg : IsCoprime B g) (h₂ : IsCoprime B 2) (h₃ : IsCoprime B 3)
    (hn : n=t^3+g*v) (hp : P=B^3*t^2+3*g*a) :
    ∃ A J, SplitShift n g B P t a v A J := by
  obtain ⟨ee,cn⟩ := h.cubeRoot hg
  have e8 : IsCoprime B (-8) := by
    rw [show (-8:ℤ) = -(2^3) by decide]
    exact h₂.pow_right.neg_right
  have cc : IsCoprime B (t^3) := coprime_mod ee (e8.mul_right cn)
  have ct := (coprime_factor cc.symm (dvd_pow_self _ (by decide : 3≠0))).symm
  have hd := h.quadratic hg hp
  obtain ⟨u',hu⟩ := difference_dvd hn (h₃.mul_right ct) ee hd
  obtain ⟨k,hk⟩ := hd
  exact ⟨3*a*u',B^4*v^2-k,hn,hp,by rw [hu];ring,by linear_combination hk⟩

#print axioms Parameter.cubeRoot
#print axioms Parameter.quadratic
#print axioms Parameter.finish

end SplitShift

end ThreeCubesResearch.NX
