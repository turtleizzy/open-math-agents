import Dec30HATorusSlice

/-! Eliminating one coordinate. A larger saving at the next scale absorbs the relation coefficients. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

variable {S : Finset ℕ} {Z : ℕ → ℤ} {X R s u h : ℕ} {l : ℤ}


def jump (m : ℕ) := 200*(m+1)

theorem relay_margin (m s : ℕ) (sp : 0 < s) :
    (96*m+48)*s + 73*s + s + 10 ≤ jump m*s := by
  unfold jump
  rw [add_mul,show 200*(m+1)*s=200*m*s+200*s by ring]
  nlinarith only [sp,show 0 ≤ m*s by omega]

theorem relay (y : Rel X R s m S Z) (xp : 2 ≤ X) (sp : 0 < s) (cap : S.card ≤ X)
    (go : ∀ i ∈ S, GoodAt M X R (jump m*s) (S.erase i) Z) :
    GoodAt M X R s S Z := by
  obtain ⟨w,i,z,v,d,b,e,a⟩ := y
  obtain ⟨u,h,l,k,r,p,g,c,n,lf,f⟩ := go i v
  choose! t dt st using f
  have j := relay_margin m s sp
  have jp : (1:ℤ) ≤ X := by omega
  let E := 2*R-20*u-s-2
  have t' (j : ℕ) (u' : j ∈ S.erase i) :
      |w j*t j| ≤ (X:ℤ)^E := by
    rw [abs_mul]
    refine (mul_le_mul (b j (mem_of_mem_erase u')) (st j u') (by positivity)
      (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ jp (by unfold E;omega)
  have z' : |l*h*z| ≤ (X:ℤ)^E := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg h)]
    have g' : (h:ℤ) ≤ (X:ℤ)^(R-24*u+1) := by exact_mod_cast g
    refine (mul_le_mul (mul_le_mul lf g' (by positivity) (by positivity)) a
      (by positivity) (by positivity)).trans ?_
    rw [←pow_add,←pow_add]
    exact pow_le_pow_right₀ jp (by unfold E;omega)
  refine ⟨u,h,l*w i,by omega,r,p,g,c,mul_ne_zero n d,?_,?_⟩
  · rw [abs_mul]
    refine (mul_le_mul lf (b i v) (by positivity) (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ jp (by omega)
  intro j' w'
  by_cases q : j'=i
  · subst j'
    refine ⟨l*h*z - ∑ j ∈ S.erase i,w j*t j,?_,?_⟩
    · have dv := dvd_sub (dvd_mul_of_dvd_right e (l*h))
        (Finset.dvd_sum (s:=S.erase i) (fun j u => dvd_mul_of_dvd_left (dt j u) (w j)))
      rw [←add_sum_erase _ _ v,mul_sub,mul_add,mul_sum] at dv
      have y (j) : (t j-l*h*Z j)*w j=w j*t j-l*h*(w j*Z j) := by ring
      simp_rw [y] at dv
      rw [sum_sub_distrib] at dv
      obtain ⟨b',e'⟩ := dv
      exact ⟨b',by linear_combination e'⟩
    have r' : |∑ j ∈ S.erase i,w j*t j| ≤ X*(X:ℤ)^E := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum t').trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le ..).trans cap) (by positivity)
    apply (abs_sub _ _).trans
    refine (add_le_add z' r').trans ?_
    rw [←one_add_mul]
    have g' : 1+(X:ℤ) ≤ (X:ℤ)^2 := by nlinarith
    apply (mul_le_mul_of_nonneg_right g' (by positivity : (0:ℤ) ≤ (X:ℤ)^E)).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ jp (by unfold E;omega)
  have q' := mem_erase.mpr ⟨q,w'⟩
  refine ⟨w i*t j',?_,?_⟩
  · rw [show w i*t j' - l*w i*h*Z j'=w i*(t j'-l*h*Z j') by ring]
    exact dvd_mul_of_dvd_right (dt j' q') _
  rw [abs_mul]
  apply (mul_le_mul (b i v) (st j' q') (by positivity) (by positivity)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ jp (by omega)

#print axioms relay

end
end ThreeCubesResearch.HA.Torus
