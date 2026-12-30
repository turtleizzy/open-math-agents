import Dec30QCLineSeed

/-! All prime powers are reached at the exceptional primes as well. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p : ℕ} [Fact p.Prime]
variable {M N R S x y z n : ℤ} {u : Bool}

omit [Fact p.Prime] in
theorem hit (hf : Frame M N R S) (hr : Row M N R S x y z)
    (h₁ : (N : ZMod (modulus p))=1)
    (h₂ : (R : ZMod (modulus p))=r0 u)
    (h₃ : (S : ZMod (modulus p))=s0 u)
    (ht : ∃ t : ZMod (modulus p), trial u (M:ZMod (modulus p)) t n (weight p)) :
    ∃ j : ℤ, (modulus p:ℤ) ∣ n-axis M N R S x y z j ∧
      ¬ (modulus p:ℤ) ∣ (weight p:ℤ)*deriv x y z (dx M N R S) (dy M N S) (dz M N R S) j := by
  obtain ⟨t,h,k⟩ := ht
  obtain ⟨a,b⟩ := sample u (M:ZMod (modulus p)) t
  rw [←h₂,←h₃] at a b
  obtain ⟨j,hx,hy,hz⟩ := reduced hf hr a (by rw [h₁]; exact b)
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective j
  refine ⟨j,?_,?_⟩
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    rw [hx,hy,hz] at h
    unfold axis cub
    push_cast
    exact h.symm
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hx,hy,hz,←h₁,←h₂,←h₃] at k
    unfold deriv slope d1 dx dy dz at *
    push_cast at k ⊢
    exact k

theorem reaches (hf : Frame M N R S) (hr : Row M N R S x y z)
    (h₁ : (N : ZMod (modulus p))=1)
    (h₂ : (R : ZMod (modulus p))=r0 u)
    (h₃ : (S : ZMod (modulus p))=s0 u)
    (ht : ∃ t : ZMod (modulus p), trial u (M:ZMod (modulus p)) t n (weight p))
    (k : ℕ) : ∃ j : ℤ, (p:ℤ)^k ∣ n-axis M N R S x y z j := by
  obtain ⟨j,he,hd⟩ := hit hf hr h₁ h₂ h₃ ht
  unfold modulus at he hd
  unfold weight at hd
  unfold axis at he ⊢
  by_cases h : p=2 ∨ p=3
  · rw [if_pos h,Nat.cast_pow] at he
    rw [if_pos h,if_pos h,Nat.cast_pow] at hd
    refine ramified he (fun e => hd ?_) k
    rwa [pow_succ',mul_dvd_mul_iff_left (show (p:ℤ)≠0 from by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  · rw [if_neg h] at he
    rw [if_neg h,if_neg h,Nat.cast_one,one_mul] at hd
    exact simple he hd k

theorem reach_perm {a b : ℤ}
    (hf : Frame M (size a b) (real u a b) (imag u a b))
    (hr : Row M (size a b) (real u a b) (imag u a b) x y z)
    (h : valid p u n a b M) (k : ℕ) :
    (∃ j : ℤ, (p:ℤ)^k ∣ n-axis M (size a b) (real u a b) (imag u a b) x y z j) ∧
    (¬special p → Function.Bijective (values (p^k) M (size a b) (real u a b) (imag u a b) x y z)) := by
  have hb := fun hs => permutes hf hr (h.2.2.2 hs).1 (h.2.2.2 hs).2 k
  refine ⟨?_,hb⟩
  by_cases hs : special p
  · obtain ⟨h₁,h₂,h₃,ht⟩ := h.2.2.1 hs
    exact reaches hf hr h₁ h₂ h₃ ht k
  · obtain ⟨j,hj⟩ := (hb hs).2 (n:ZMod (p^k))
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective j
    rw [←cast_axis,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Nat.cast_pow] at hj
    exact ⟨j,hj⟩

#print axioms hit
#print axioms reaches
#print axioms reach_perm

end Line

end ThreeCubesResearch.QC
