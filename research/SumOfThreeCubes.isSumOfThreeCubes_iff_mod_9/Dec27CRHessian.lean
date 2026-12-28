import Dec27CRHessianRead

/-! One integer ratio suffices if the indicated content is trivial
    and the resulting pair sum is squarefree and prime to three.
    A free rational multiplier permits nonintegral Hessian inputs. -/
namespace ThreeCubesResearch.CRHessian

theorem single {n a b c i k p q : ℤ} (h t u w d : ℚ)
    (hw : W n h t u=w^2)
    (hg : G h (C n h t u) (j n h t u)≠0)
    (ha : G h (C n h t u) (j n h t u)*a=3*n*w^2)
    (hd : d ≠ 0)
    (hb : d*A h t u=b)
    (hi : d*u=i)
    (hc : d*C n h t u=c)
    (hk : d*(1+j n h t u)=1+k)
    (hp : d*P h (C n h t u) (j n h t u)=3*p)
    (hq : d*Q h (C n h t u) (j n h t u)=3*q)
    (cop : IsCoprime c (1+k)) (sf : Squarefree (3*a)) :
    ∃ x y : ℤ, x^3+y^3+(a-x)^3=n := by
  let g := c*(3*q)+(1+k)*(3*p)
  have eg : (g:ℚ) = d^2*G h (C n h t u) (j n h t u) := by
    unfold g G
    push_cast
    rw [←hp,←hq,←hc,←hk]
    ring
  have ew : (b:ℚ)*c-i*(1+k)=(d*w)^2 := by
    rw [←hb,←hi,←hc,←hk]
    unfold W at hw
    linear_combination d^2*hw
  have ea : (g:ℚ)*a=3*n*(d*w)^2 := by
    rw [eg]
    linear_combination d^2*ha
  obtain ⟨y,hy⟩ := integral_second ew rfl ea cop
  have ey : (g:ℚ)*y=n*((b:ℚ)*(3*p)+i*(3*q)) := by exact_mod_cast hy
  rw [eg,←hb,←hp,←hi,←hq] at ey
  have hy' : G h (C n h t u) (j n h t u)*y=n*V n h t u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    unfold V
    linear_combination ey
  obtain ⟨x,hx⟩ := two h t u w hw hg ha hy' (right_ne_zero_of_mul sf.ne_zero)
    sf (dvd_mul_right _ _)
  exact ⟨x,y,hx⟩

theorem unit {n a h t u : ℤ}
    (hu : h^3-3*n*h*t*u-n*t^3-n^2*u^3=1)
    (hc : (h^2-n*t*u) ≡ h [ZMOD 3])
    (hg : 2*(h^2-n*t*u)^2+(h+4)*(h^2-n*t*u)+2*h ≠ 0)
    (ha : (2*(h^2-n*t*u)^2+(h+4)*(h^2-n*t*u)+2*h)*a =
        3*n*(h*t+n*u^2)^2)
    (sf : Squarefree (3*a)) :
    ∃ x y : ℤ, x^3+y^3+(a-x)^3=n := by
  let c := h^2-n*t*u
  obtain ⟨p,hp⟩ : 3 ∣ c + 2*h := by
    unfold c
    unfold Int.ModEq at hc
    omega
  obtain ⟨q,hq⟩ : 3 ∣ 2*c+3+h := by
    unfold c
    unfold Int.ModEq at hc
    omega
  have hj : j n h t u=0 := by
    have hm : M n h t u=1 := by unfold M; exact_mod_cast hu
    rw [j,hm]
    norm_num
  have eg : G h (C n h t u) (j n h t u)=
      ((2*c^2+(h+4)*c+2*h:ℤ):ℚ) := by
    unfold G P Q
    rw [hj]
    unfold C c
    push_cast
    ring
  apply single (b:=t^2+h*u) (i:=u) (c:=c) (k:=0) (p:=p) (q:=q)
    h t u (B n h t u) 1
  · rw [square_form,hj]
    ring
  · rw [eg]
    exact_mod_cast hg
  · rw [eg]
    unfold B
    exact_mod_cast ha
  · norm_num
  · rw [one_mul]
    unfold A
    push_cast
    rfl
  · rw [one_mul]
  · rw [one_mul]
    unfold C c
    push_cast
    rfl
  · rw [hj]
    norm_num
  · rw [one_mul,P,hj,add_zero]
    unfold C
    exact_mod_cast hp
  · rw [one_mul,Q,hj,sub_zero]
    unfold C
    exact_mod_cast hq
  · exact ⟨0,1,by ring⟩
  · exact sf

#print axioms single
#print axioms unit

end ThreeCubesResearch.CRHessian
