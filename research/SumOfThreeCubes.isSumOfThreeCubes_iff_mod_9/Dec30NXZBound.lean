import Dec30NXZEstimate

/-! Cube values force a very small integer parameter. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Cubic42
open Toric.Degree42

def K (t : ℤ) := X t*G t^2

theorem other {p q z : ℤ} (e : p*q^2=z^3) :
    ∃ r : ℤ, p*q=z*r ∧ p^2*q=r^3 := by
  by_cases h : z=0
  · rw [h] at e
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_eq_zero,pow_eq_zero_iff] at e
    rcases e with a|a <;> exact ⟨0,by simp [a],by simp [a]⟩
  have c : (p*q)^3=z^3*(p^2*q) := by rw [←e];ring
  have d : z∣p*q := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp ⟨_,c⟩
  obtain ⟨r,k⟩ := d
  refine ⟨r,k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 h)
  rw [←c,k,mul_pow]

theorem factor {t z : ℤ} (e : K t=z^3) :
    ∃ x : ℤ, x%27=0 ∧
      R t=(T t-x)*(T t^2+T t*x+x^2+3*19683^2*W t) := by
  unfold K at e
  obtain ⟨r,k,h⟩ := other e
  have f : (z-r)^3 + 3*W t*(z-r) = W t*(G t - X t) := by
    have k' : W t=z*r := k
    have j : W t*(G t-X t)=z^3-r^3 := by
      unfold W
      linear_combination e-h
    rw [j,k']
    ring
  refine ⟨19683*(z-r),by omega,?_⟩
  unfold R L
  linear_combination 19683^3*f

theorem bound {t z : ℤ} (e : K t=z^3) : |t|<56 := by
  by_contra! h
  obtain ⟨l,u⟩ := estimate h
  have wp : 0<W t := by linarith
  obtain ⟨x,hx,xv⟩ := factor e
  have ht := Tmod t
  let S := T t^2+T t*x+x^2+3*19683^2*W t
  have sp : 3*19683^2*W t≤S := by
    unfold S
    nlinarith [sq_nonneg (T t),sq_nonneg x,sq_nonneg (T t+x)]
  have spos : 0≤S := by linarith
  have g : T t-x≤ -4 ∨ 4≤T t-x := by omega
  change R t=(T t-x)*S at xv
  rcases g with g|g
  · linarith [mul_le_mul_of_nonneg_right g spos]
  linarith [mul_le_mul_of_nonneg_right g spos]

#print axioms bound
end Cubic42

end ThreeCubesResearch.NX
