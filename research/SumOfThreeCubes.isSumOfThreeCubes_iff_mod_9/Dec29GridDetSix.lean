import Dec29GridDetWindow
import Dec29GridDetPair

/-! Pointwise equivalences stated directly using the six determinants. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
open CubicBalance.CREstimate
noncomputable section
variable {z X Y : ℂ}

variable {m b g : ℤ} {k : ℕ}

def six (X Y z : ℂ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) :=
  8*relative X Y z q A B*relative Y X z q A B

theorem exact_iff (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (hn : ¬∃ t : ℤ, t^3=n) :
    IsSumOfThreeCubes n ↔
      ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis), q.norm ≤ twistBound n ∧
      Conditions n q A B ∧ six X Y z q A B=27*(n:ℂ)^2 := by
  rw [pointwise hn]
  unfold ExistsAt six
  refine exists_congr fun q => exists_congr fun A => exists_congr fun B =>
    and_congr_right fun _ => and_congr_right fun h => ?_
  rw [paired hz hs hp h.ne]
  exact_mod_cast Iff.rfl

theorem size_window (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (h : Window n m q A B a b g) :
    ‖six X Y z q A B‖=(n:ℝ)^2*(cost n a b g:ℝ) := by
  have hn : 0 ≤ cost n a b g := by unfold cost;positivity
  unfold six
  rw [paired hz hs hp h.ne,window_value h]
  push_cast
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem small_six (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (hm : m=2^k) (hm' : 4 ≤ m) (hn : ¬∃ t : ℤ, t^3=n) :
    IsSumOfThreeCubes n ↔
      ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis) (a b g : ℤ), q.norm ≤ twistBound n ∧
      Window n m q A B a b g ∧ ‖six X Y z q A B‖ < (n:ℝ)^2*(27*((m:ℝ)-1)^6) := by
  rw [small_iff hm hm' hn]
  unfold Small
  refine exists_congr fun q => exists_congr fun A => exists_congr fun B =>
    exists_congr fun a => exists_congr fun b => exists_congr fun g =>
    and_congr_right fun _ => and_congr_right fun h => ?_
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (fun e : n=0 => hn ⟨0,by simp [e]⟩)
  rw [size_window hz hs hp h,mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hn')]
  exact_mod_cast Iff.rfl

#print axioms exact_iff
#print axioms size_window
#print axioms small_six
end

end ThreeCubesResearch.GridDet
