import Dec30QCNormPrime
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.GCongr

/-! A degree-four divisor bound for the determinant at primitive integer Hesse parameters. -/
namespace ThreeCubesResearch.QC

namespace Hesse

def Level (n p q k : ℤ) : Prop := q^3 = n+2*p^3+3*p*q*k

def det (n p q k : ℤ) :=
  (q*k)^2*(2*p^2+3*q*k)-3*p*n*(p^2+2*q*k)-3*n^2

def F (n p q k : ℤ) := k*(3*k^3+13*k*p*q-3*n)

def Return (n p q k : ℤ) : Prop := det n p q k ∣ 3*p*n*(n+q^3)

private def A (p q k : ℤ) :=
  30*k^2*p^4*q + 20*k*p^6 - 45*k*p^3*q^3 + k*q^6 - 22*p^5*q^2 + 24*p^2*q^5

private def B (p q k : ℤ) :=
  -10*k^3*p*q^2 + 30*k^2*p^3*q + 5*k^2*q^4 + 30*k*p^5 -
    51*k*p^2*q^3 - 33*p^4*q^2 + 36*p*q^5

private def M (p q k : ℤ) :=
  3*k^3*q^2 - 7*k^2*p^2*q - 15*k*p^4 + 12*k*p*q^3 + 9*p^3*q^2 - 3*q^5

set_option maxHeartbeats 580000

theorem level_eq {n p q k : ℤ} (he : Level n p q k) :
    n=q^3-2*p^3-3*p*q*k := by
  unfold Level at he
  linarith

private theorem identity {n p q k : ℤ} (he : Level n p q k) :
    q^9*F n p q k=det n p q k*A p q k+p*n*(n+q^3)*B p q k := by
  rw [level_eq he]
  unfold F det A B
  ring

theorem det_eq {n p q k : ℤ} (he : Level n p q k) :
    det n p q k = q*M p q k - 6*p^6 := by
  rw [level_eq he]
  unfold det M
  ring

theorem first {n p q k : ℤ} (he : Level n p q k) (h : Return n p q k) :
    det n p q k ∣ q^9*(3*F n p q k) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨3*A p q k+u*B p q k,?_⟩
  linear_combination 3*identity he + B p q k*hu

private theorem two {w L P q : ℤ} (hc : IsCoprime P q) (h : w=q*L-2*P) :
    ∃ x y : ℤ, x*w+y*q=2 := by
  obtain ⟨u,v,hv⟩ := hc
  exact ⟨-u,2*v+u*L,by linear_combination 2*hv-u*h⟩

private theorem remove_three {n p q k : ℤ} (he : Level n p q k) (hc : IsCoprime p q) :
    ∃ e w : ℤ, det n p q k=e*w ∧ e∣3 ∧ ∃ x y : ℤ, x*w+y*q=2 := by
  by_cases h₃ : 3 ∣ q
  · obtain ⟨r,hr⟩ := h₃
    let L := k^3*q^2 - 7*k^2*p^2*r - 5*k*p^4 + 4*k*p*q^3 + 3*p^3*q^2 - q^5
    refine ⟨3,q*L-2*p^6,?_,dvd_refl _,two hc.pow_left rfl⟩
    rw [det_eq he]
    unfold M L
    rw [hr]
    ring
  · have h₀ := Int.prime_three.coprime_iff_not_dvd.mpr h₃
    refine ⟨1,det n p q k,by ring,one_dvd _,
      two (P:=3*p^6) (L:=M p q k) (h₀.mul_left hc.pow_left) ?_⟩
    rw [det_eq he]
    ring

theorem quartic {n p q k : ℤ} (he : Level n p q k) (hc : IsCoprime p q)
    (h : Return n p q k) : det n p q k ∣ 1536*F n p q k := by
  obtain ⟨e,w,hw,⟨u,hu⟩,x,y,hy⟩ := remove_three he hc
  have h₁ := first he h
  rw [hw,hu,show q^9*(e*u*F n p q k) = e*(q^9*(u*F n p q k)) by ring] at h₁
  have h₂ := (mul_dvd_mul_iff_left (show e ≠ 0 by intro h;rw [h] at hu;simp at hu)).mp h₁
  have h₃ : y*q ≡ 2 [ZMOD w] :=
    Int.modEq_iff_dvd.mpr ⟨x,by linear_combination -hy⟩
  have h₄ : w ∣ 2^9*(u*F n p q k) := by
    apply ((h₃.pow 9).mul_right (u*F n p q k)).dvd_iff.mp
    rw [mul_pow,mul_assoc]
    exact dvd_mul_of_dvd_right h₂ _
  rw [hw,show 1536*F n p q k = e*(2^9*(u*F n p q k)) by
    linear_combination 512*F n p q k*hu]
  exact mul_dvd_mul (dvd_refl e) h₄

theorem odd_quartic {n p q k : ℤ} (he : Level n p q k) (hc : IsCoprime p q)
    (ho : IsCoprime 2 q) (h : Return n p q k) : det n p q k ∣ 3*F n p q k := by
  obtain ⟨x,y,hxy⟩ := (show IsCoprime (2^9:ℤ) (q^9) from ho.pow)
  have ht : det n p q k ∣ 2^9*(3*F n p q k) := by
    rw [← mul_assoc]
    exact quartic he hc h
  rw [show 3*F n p q k=x*(2^9*(3*F n p q k))+y*(q^9*(3*F n p q k)) by
    linear_combination -3*F n p q k*hxy]
  exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right (first he h) _)

#print axioms quartic
#print axioms odd_quartic

end Hesse

end ThreeCubesResearch.QC
