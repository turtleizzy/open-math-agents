import Dec30QCFluxHeight

/-! Elementary exponential estimates on coefficient sums after clearing all rational denominators. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {p q : ℕ → Poly} {R T : Poly}


variable {h : ℕ} {y : ℚ}

theorem Region.one (g : Region l m a N) : 1≤N := by linarith [g.big]

theorem Row.size (s : Row a u d L (N^h) P Q) (g : Region l m a N) :
    mass 1 P ≤ N^(d+h) ∧ mass 1 Q ≤ N^(d+h) := by
  have hd : (d:ℚ)+1 ≤ N^d := by
    apply le_trans (b:=(2:ℚ)^d)
    · exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=d))
    exact pow_le_pow_left₀ (by norm_num) (by linarith [g.big]) _
  rw [pow_add]
  have k := mul_le_mul_of_nonneg_right hd (pow_nonneg g.pos.le h)
  exact ⟨s.bounds.1.trans k,s.bounds.2.trans k⟩

theorem budget_bound (g : Region l m a N) (d i h : ℕ) :
    budget N (N^(d+h)) d i ≤ N^(2*d+3*i+h) := by
  have hg : (((d+i).choose i):ℚ) ≤ N^(d+i) := by
    apply le_trans (b:=(2:ℚ)^(d+i))
    · exact_mod_cast Nat.choose_le_two_pow (d+i) i
    exact pow_le_pow_left₀ (by norm_num) (by linarith [g.big]) _
  have hh : (11*N)^i ≤ N^(2*i) := by
    rw [pow_mul]
    have := g.pos
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [g.big]) _
  unfold budget
  have := g.pos
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hg hh (by positivity)
    (by positivity)) (by positivity))
  rw [← pow_add,← pow_add,show d+i+2*i+(d+h)=2*d+3*i+h by omega]

theorem clearRow_dg (a : ℚ) (j : ℕ) (hp : P.natDegree ≤ d) :
    (clearRow a d j P).natDegree ≤ d :=
  (natDegree_C_mul_le _ _).trans hp

theorem clearRow_bound (g : Region l m a N) (h : ℕ)
    (hp : mass 1 P ≤ budget N (N^(d+h)) d j) :
    mass 1 (clearRow a (d+5*j) j P) ≤ N^(3*d+10*j+2+h) := by
  rw [clearRow,mass_C_mul,abs_mul,abs_of_pos (show (0:ℚ)<24 by norm_num),abs_pow]
  have hg := g.pos
  have hm := mul_le_mul g.big (pow_le_pow_left₀ (abs_nonneg a) g.den (2*j+1+(d+5*j)))
    (by positivity) hg.le
  apply le_trans (mul_le_mul hm (hp.trans (budget_bound g d j h))
    (mass_nonneg zero_le_one P) (by positivity))
  rw [← pow_succ',←pow_add,show 2*j+1+(d+5*j)+1+(2*d+3*j+h)=3*d+10*j+2+h by omega]

theorem cleared_ne (g : Region l m a N)
    (hn : P.eval x ≠ y*Q.eval x) :
    (clearRow a d j P).eval x ≠ y*(clearRow a d j Q).eval x := by
  unfold clearRow
  rw [eval_mul,eval_mul,eval_C,mul_left_comm y]
  exact fun e => hn (mul_left_cancel₀
    (mul_ne_zero (show (24:ℚ)≠0 by norm_num) (pow_ne_zero _ g.scale.nonzero)) e)

#print axioms Row.size
#print axioms budget_bound
#print axioms clearRow_bound

end
end Flux

end ThreeCubesResearch.QC
