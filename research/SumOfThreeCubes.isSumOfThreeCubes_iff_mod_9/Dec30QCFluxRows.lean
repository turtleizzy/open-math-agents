import Dec30QCFluxDivide

/-! Both formal rows become scalar divided derivatives after applying the matrix recurrence. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {p q : ℕ → Poly}

theorem Jet.pval (s : Jet l m p q) (a : ℚ) (i : ℕ) :
    C a*((i:S)+1)*val a (p (i+1)) =
      val a (D l m)*δ (val a (p i)) - (i:S)*δ (val a (D l m))*val a (p i) -
        C a*(val a (B l m)*val a (p i)+val a (U l m)*val a (q i)) := by
  have e := congrArg (val a) (s.rowP i)
  simp only [map_add,map_sub,map_mul,map_natCast,map_one] at e
  rw [val_der,val_der]
  linear_combination C a*e

theorem Jet.qval (s : Jet l m p q) (a : ℚ) (i : ℕ) :
    C a*((i:S)+1)*val a (q (i+1)) =
      val a (D l m)*δ (val a (q i)) - (i:S)*δ (val a (D l m))*val a (q i) +
        C a*((val a (V l m)-val a (B l m))*val a (q i)+val a (W l m)*val a (p i)) := by
  have e := congrArg (val a) (s.rowQ i)
  simp only [map_add,map_sub,map_mul,map_natCast,map_one] at e
  rw [val_der,val_der]
  linear_combination C a*e

theorem Jet.first (s : Jet l m p q) (h : Branch l m a r v w) :
    Divides a (val a (D l m)) (fun i => v*(val a (q i)*r-val a (p i))) := by
  intro i
  simp only [Derivation.leibniz,map_sub,smul_eq_mul]
  linear_combination v*r*s.qval a i - v*s.pval a i -
    (val a (q i)*r-val a (p i))*h.dv - v*val a (q i)*h.dr

theorem Jet.second (s : Jet l m p q) (h : Branch l m a r v w) :
    Divides a (val a (D l m)) (fun i =>
      w*(lp l m a r*val a (p i)+lq l m a r*val a (q i))) := by
  intro i
  simp only [Derivation.leibniz,map_add,smul_eq_mul]
  linear_combination w*lp l m a r*s.pval a i + w*lq l m a r*s.qval a i -
    (lp l m a r*val a (p i)+lq l m a r*val a (q i))*h.dw -
    w*val a (p i)*h.dlp - w*val a (q i)*h.dlq

#print axioms Jet.first
#print axioms Jet.second

end
end Flux

end ThreeCubesResearch.QC
