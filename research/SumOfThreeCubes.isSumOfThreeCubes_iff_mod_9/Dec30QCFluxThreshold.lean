import Dec30QCFluxSpecial

/-! The only possible unbounded near-flex case for a noncube is the twice-cube family. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b : ℕ}

variable (s : Point l m n c k p q t N) (g : Huge N |k|) (h : Short N k c p q P Q d)
include s g h

theorem Point.twist (hy : y≠0) (he : E l m P Q=4*C y*X^(3*d)) :
    ∃ w : ℚ, n=y*w^3 := by
  have e := h.special l m
  rw [he,eval_mul,eval_mul,eval_ofNat,eval_C,eval_pow,eval_X,Nat.mul_comm 3 d,
    pow_mul] at e
  have hq : Q.eval (c/k)≠0 := by
    intro h₀
    have hn := mul_ne_zero (mul_ne_zero (by norm_num : (4:ℚ)≠0) hy)
      (pow_ne_zero 3 (pow_ne_zero d (div_ne_zero s.cn g.ne)))
    exact hn (by rw [e,h₀,zero_pow (by decide : 3≠0),zero_mul])
  refine ⟨(c/k)^d*q/(Q.eval (c/k)*c),?_⟩
  rw [div_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero hq s.cn))).mpr
  linear_combination -(Q.eval (c/k)^3/4)*s.eq - (q^3/4)*e

end
end Flux

namespace Flux
open Polynomial
noncomputable section

variable {l m a r n c k p q t : ℚ} {T : ℕ}

theorem threshold (f : Envelope l m a r (T:ℚ))
    (s : Point l m n c k p q t (T:ℚ))
    (hn : ∀ w : ℚ, w^3≠n) (hk : (T:ℚ)^100000000 < |k|) :
    l=0 ∧ m=0 ∧ ∃ x : ℚ, n=2*x^3 := by
  have g : Huge (T:ℚ) |k| := ⟨f.big,hk⟩
  obtain ⟨P,Q,d,h⟩ := s.choose g f
  obtain ⟨y,hy,he⟩ := s.mono g h f
  obtain ⟨w,rfl⟩ := s.twist g h hy he
  have hi : ∀ a : ℚ, a^3≠y := by
    intro x hx
    exact hn (x*w) (by rw [mul_pow,hx])
  obtain ⟨_,hl,hm,x,hx⟩ := monomial hi h.dp h.dq h.pz h.qn he
  exact ⟨hl,hm,x*w,by rw [hx,mul_pow,mul_assoc]⟩

#print axioms Point.twist
#print axioms threshold


end
end Flux

end ThreeCubesResearch.QC
