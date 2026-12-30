import Dec30QCFluxScalar

/-! The envelope follows from the ordinary heights of two rational plane coefficients. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem zq {x : ℚ} (h : x∈ZQ) : PowerSeries.C x∈O := by
  apply of_coeff
  intro i
  rw [PowerSeries.coeff_C]
  split
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,hj.symm⟩
  exact ⟨0,by simp⟩

theorem Inputs.clears (s : Inputs l m r H) : Clears l m (denom l r) := by
  have e : denom l r=12*r^4*(D l m).eval 0 := by
    simp [denom,aux,D,discr]
    ring
  have ht : aux l r∈ZQ :=
    ZQ.sub_mem (ZQ.pow_mem s.clear 3)
      (ZQ.mul_mem (by simp) (ZQ.pow_mem s.rl 3))
  have hne : denom l r≠0 := by
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 s.rne)) (regular l m)
  refine ⟨hne,
    zq (ZQ.mul_mem (ZQ.mul_mem (by simp) s.clear) ht),?_,?_,?_,?_⟩
  · apply zq
    rw [show denom l r/12=16*r*aux l r by unfold denom; ring]
    exact ZQ.mul_mem (ZQ.mul_mem (by simp) s.clear) ht
  · rw [← map_mul]
    apply zq
    rw [show denom l r*l=192*(r*l)*aux l r by unfold denom; ring]
    exact ZQ.mul_mem (ZQ.mul_mem (by simp) s.rl) ht
  · rw [← map_mul]
    apply zq
    rw [show denom l r*m=192*(r*m)*aux l r by unfold denom; ring]
    exact ZQ.mul_mem (ZQ.mul_mem (by simp) s.rm) ht
  rw [e,mul_div_cancel_right₀ _ (regular l m)]
  exact zq (ZQ.mul_mem (by simp) (ZQ.pow_mem s.clear 4))

theorem Inputs.left (s : Inputs l m r H) : |l| ≤ H := by
  have h := s.rl_bound
  rw [abs_mul] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (int_abs s.clear s.rne)).trans h

theorem Inputs.right (s : Inputs l m r H) : |m| ≤ H := by
  have h := s.rm_bound
  rw [abs_mul] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (int_abs s.clear s.rne)).trans h

theorem Inputs.grow (s : Inputs l m r H) : H ≤ H^200 :=
  le_self_pow₀ (by linarith [s.big]) (by decide)

theorem Inputs.envelope (s : Inputs l m r H) :
    Envelope l m ((denom l r)^8) r (H^200) := by
  have h₁ : |(denom l r)^8| ≤ H^56 := by
    rw [abs_pow,show 56=7*8 by decide,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) s.size _
  exact ⟨limit s.clears.scale s.big s.left s.right h₁,s.left.trans s.grow,
    s.right.trans s.grow,s.clear,s.rne,s.bound.trans s.grow,s.rl,s.rm⟩

theorem main (f : Inputs l m r (T:ℚ))
    (s : Point l m n c k p q t ((T:ℚ)^200))
    (hn : ∀ w : ℚ, w^3≠n) (hk : (T:ℚ)^20000000000 < |k|) :
    l=0 ∧ m=0 ∧ ∃ x : ℚ, n=2*x^3 := by
  have e := f.envelope
  rw [← Nat.cast_pow] at e s
  exact threshold e s hn (by rw [Nat.cast_pow,← pow_mul]; exact hk)

#print axioms Inputs.clears
#print axioms Inputs.envelope
#print axioms main


end
end Flux

end ThreeCubesResearch.QC
