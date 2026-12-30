import Dec30QCTunnelTable

/-! A determinant relation with bounded coefficients suffices to transfer an exact rational functional. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

variable {g : ℕ → Pt → ℤ} {r s t : ℤ}

theorem smooth_pos (pr : Primes p q) (h : Smooth p q X) : 0 < X := by
  obtain ⟨i,j,rfl⟩ := h
  exact Nat.mul_pos (pow_pos pr.left.pos _) (pow_pos pr.right.pos _)

theorem selfspan (pr : Primes p q) (h : Smooth p q X) : Span p q X X :=
  ⟨h,smooth_pos pr h,dvd_refl _,Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.left.pos pr.right.pos)⟩

theorem coefficient (f : Row n F) (pr : Primes p q) (pk : 0 < K) (pl : 0 < L)
    (det : Restricted p q A F K)
    (sx : Span p q B X) (sy : Span p q B Y) (mx : Smooth p q X) (my : Smooth p q Y)
    (fx : Fits A F L X u) (fy : Fits A F L Y v) :
    ∃ a : ℤ, K*area u v = (B:ℤ)^2*a ∧ |a| ≤ price p q K L := by
  obtain ⟨a,e⟩ := det B sx.smooth _ _
    (fx.1.drop f sx.pos (smooth_pos pr mx) sx.sub)
    (fy.1.drop f sy.pos (smooth_pos pr my) sy.sub)
  refine ⟨a,e,?_⟩
  have d := small_area (scaled_len pl sx fx) (scaled_len pl sy fy)
  have pb := sx.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (B:ℤ)^2)
  conv_lhs => rw [← abs_of_nonneg (sq_nonneg (B:ℤ)),← abs_mul,← e,abs_mul,abs_of_pos pk]
  apply (mul_le_mul_of_nonneg_left d pk.le).trans_eq
  unfold price
  ring

theorem cramer (pk : 0 < K) (pb : 0 < B) (hv : area u v ≠ 0)
    (ha : K*area w v=(B:ℤ)^2*a)
    (hb : K*area u w=(B:ℤ)^2*b)
    (hc : K*area u v=(B:ℤ)^2*c) :
    c ≠ 0 ∧ eqn u v w a b c := by
  have cn : c ≠ 0 := fun e => mul_ne_zero pk.ne' hv (by rw [hc,e,mul_zero])
  unfold area at ha hb hc
  have nz : (B:ℤ)^2 ≠ 0 := by positivity
  refine ⟨cn,?_,?_⟩
  · apply mul_left_cancel₀ nz
    linear_combination -u.1*ha-v.1*hb+w.1*hc
  · apply mul_left_cancel₀ nz
    linear_combination -u.2*ha-v.2*hb+w.2*hc

def Reads (g : ℕ → Pt → ℤ) (X : ℕ) (u : Pt) (r s t : ℤ) : Prop :=
  t*g X u=r*u.1+s*u.2

theorem Table.carry (tr : Table p q A F K L R N g) (f : Row n F)
    (pr : Primes p q) (pk : 0 < K) (pl : 0 < L) (det : Restricted p q A F K)
    (sx : Span p q B X) (sy : Span p q B Y) (mx : Smooth p q X) (my : Smooth p q Y)
    (nx : N ≤ X) (ny : N ≤ Y)
    (fu : Fits A F L X u) (fv : Fits A F L X v) (fw : Fits A F L Y w)
    (nz : area u v ≠ 0) (h : Reads g X u r s t) (e : Reads g X v r s t) :
    Reads g Y w r s t := by
  obtain ⟨a,ha,ba⟩ := coefficient f pr pk pl det sy sx my mx fw fv
  obtain ⟨b,hb,bb⟩ := coefficient f pr pk pl det sx sy mx my fu fw
  obtain ⟨c,hc,bc⟩ := coefficient f pr pk pl det sx sx mx mx fu fv
  obtain ⟨cn,eq⟩ := cramer pk sx.pos nz ha hb hc
  have v0 := tr.move sx sy mx my nx ny fu fv fw ba bb bc eq
  unfold Reads at h e ⊢
  apply mul_left_cancel₀ cn
  linear_combination -t*v0+a*h+b*e+r*eq.1+s*eq.2

#print axioms coefficient
#print axioms Table.carry

end
end Tunnel

end ThreeCubesResearch.QC
