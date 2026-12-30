import Dec30QCNormDisc
import Dec30QCSecFull

/-! Every rational root rejected by the coefficient test forces a split prime cube in the level. -/
namespace ThreeCubesResearch.QC

open SecantMap

set_option maxHeartbeats 720000

theorem disc_identity {m n b s l v : ℚ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : m+n ≠ 0) (hs : s ≠ 0) (hb : b*s=n-m*v)
    (ht : s^3+3*s*l^2+4*m*v^3=4*n) (hd : elim n m b s l = 0)
    (hc : coeff n m b s = 0) :
    n*(2*v+1)+m*v*(v+2) = 0 ∧
    s^3*(v+2)*(v^2+v+1)^3 = 27*v^2*(v+1)^3*(2*v^2-v+2)*n := by
  have h₀ : num n m b s l = 0 := by
    have he := back n m b 0 s l
    have he' : surface n m b s l=0 := by
      rw [surface,hb]
      linear_combination m^2*ht
    rw [hd,hc,he'] at he
    have hb' : b ≠ 0 := by
      intro e
      simp [coeff,e,hn,hp] at hc
    by_contra e
    apply mul_ne_zero hb' (pow_ne_zero 2 e)
    linear_combination he
  have hv : n*(2*v+1)+m*v*(v+2) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hm
    unfold coeff at hc
    rw [← mul_pow,mul_assoc 2 b s,hb] at hc
    linear_combination hc
  refine ⟨hv,?_⟩
  have h₁ : 3*b*l+m*(1-v)*(v+2)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hm
    have he := (mul_eq_zero.mp h₀).resolve_left hs
    rw [show b*(m+2*n)*s=b*s*(m+2*n) by ring,hb] at he
    linear_combination -he - m*hv
  have h₂ : (2*v+1)*b*s+3*m*v*(v+1)=0 := by
    rw [mul_assoc,hb]
    linear_combination hv
  have h₃ : 9*v*(v+1)*l=(1-v)*(v+2)*(2*v+1)*s := by
    apply mul_left_cancel₀ hm
    linear_combination 3*l*h₂-s*(2*v+1)*h₁
  linear_combination (27*v^2*(v+1)^2*(v+2)*ht -
    s*(v+2)*((1-v)*(v+2)*(2*v+1)*s+9*v*(v+1)*l)*h₃ -
    108*v^4*(v+1)^2*hv)/4

theorem disc_exception {n s : ℤ} {l u z : ℚ} (hz : z ≠ 0) (hn : n ≠ 0)
    (hp : z^3+n ≠ 0) (hs : s ≠ 0) (h : (s:ℚ)^3+3*s*l^2+4*u^3=4*(n:ℚ))
    (hf : fiber (n:ℚ) s l u z = 0)
    (hc : coeff (n:ℚ) (z^3) (prod n s u z) s = 0) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ)^3 ∣ n := by
  have hs' : (s:ℚ) ≠ 0 := by exact_mod_cast hs
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [fiber_value _ hs'] at hf
  have hd := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 2 hs')
  let v := u/z
  have e : z*v=u := by unfold v;field_simp
  have hb : prod n s u z*s=(n:ℚ)-z^3*v := by
    have he := eq_prod (n:=n) (u:=u) (z:=z) hs'
    linear_combination -he+z^2*e
  have ht : (s:ℚ)^3+3*s*l^2+4*z^3*v^3=4*(n:ℚ) := by
    rw [mul_assoc 4 (z^3),← mul_pow,e]
    exact h
  obtain ⟨h₁,h₂⟩ := disc_identity (pow_ne_zero 3 hz) hn' hp hs' hb ht hd hc
  exact Norm.disc_cube hn' (pow_ne_zero 3 hz) hp h₁ h₂

#print axioms disc_identity
#print axioms disc_exception

end ThreeCubesResearch.QC
