import Dec30QCFluxJet

/-! The height cost of differentiation is controlled by one binomial coefficient. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {p q : ℕ → Poly} {R T : Poly}


structure Limit (l m a N : ℚ) : Prop extends Region l m a N where
  dm : mass 1 (D l m) ≤ N
  um : mass 1 (U l m) ≤ N
  vm : mass 1 (V l m) ≤ N
  wm : mass 1 (W l m) ≤ N
  bm : mass 1 (B l m) ≤ N

theorem Limit.action_mass (b : Limit l m a N) (hd : P.natDegree ≤ d+5*i)
    (hp : mass 1 P≤H) (hq : mass 1 Q≤H)
    (hr : mass 1 R≤2*N) (ht : mass 1 T≤N) :
    mass 1 (action l m i R T P Q) ≤ 11*N*((d:ℚ)+i+1)*H := by
  have dp : mass 1 (derivative P) ≤ ((d:ℚ)+5*i)*H := by
    apply (mass_deriv hd).trans
    push_cast
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have dd : mass 1 (derivative (D l m)) ≤ 6*N := by
    apply (mass_deriv (degree_D l m)).trans
    push_cast
    exact mul_le_mul_of_nonneg_left b.dm (by norm_num)
  have hz : mass 1 (R-(i:Poly)*derivative (D l m)) ≤ 2*N+i*(6*N) := by
    apply (mass_sub zero_le_one _ _).trans
    rw [mass_const_mul]
    exact add_le_add hr (mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg i))
  unfold action
  apply (mass_add zero_le_one _ _).trans
  apply le_trans (add_le_add (mass_add zero_le_one _ _) (prod_sup zero_le_one ht hq))
  apply le_trans (add_le_add
    (add_le_add (prod_sup zero_le_one b.dm dp) (prod_sup zero_le_one hz hp)) le_rfl)
  have nn := b.pos.le
  have hh := (mass_nonneg zero_le_one P).trans hp
  have h : 0 ≤ ((d:ℚ)*10+8)*N*H := by positivity
  linarith

def budget (N H : ℚ) (d i : ℕ) :=
  ((d+i).choose i:ℚ)*(11*N)^i*H

theorem budget_next (N H : ℚ) (d i : ℕ) :
    ((i:ℚ)+1)*budget N H d (i+1) = 11*N*((d:ℚ)+i+1)*budget N H d i := by
  have h : ((d:ℚ)+i+1)*((d+i).choose i:ℚ) =
      ((d+i+1).choose (i+1):ℚ)*((i:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (d+i) i
  unfold budget
  rw [← Nat.add_assoc d i 1]
  linear_combination -(11*N)^(i+1)*H*h

theorem Jet.growth (s : Jet l m p q) (b : Limit l m a N) (hd : 0 < d)
    (dp : (p 0).natDegree ≤ d) (dq : (q 0).natDegree ≤ d)
    (hp : mass 1 (p 0) ≤ H) (hq : mass 1 (q 0) ≤ H) (i : ℕ) :
    mass 1 (p i) ≤ budget N H d i ∧ mass 1 (q i) ≤ budget N H d i := by
  induction i with
  | zero => simpa [budget] using And.intro hp hq
  | succ i ih =>
    obtain ⟨d₁,d₂⟩ := s.degree hd dp dq i
    have hi : 0 < (i:ℚ)+1 := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ hi
      rw [budget_next,← abs_of_pos hi,← mass_C_mul,s.opP]
      exact b.action_mass d₁ ih.1 ih.2
        (by rw [mass_neg]; linarith [b.bm,b.pos])
        (by rw [mass_neg]; exact b.um)
    apply le_of_mul_le_mul_left _ hi
    rw [budget_next,← abs_of_pos hi,← mass_C_mul,s.opQ]
    exact b.action_mass d₂ ih.2 ih.1
      ((mass_sub zero_le_one _ _).trans (by linarith [b.vm,b.bm])) b.wm

#print axioms budget_next
#print axioms Jet.growth

end
end Flux

end ThreeCubesResearch.QC
