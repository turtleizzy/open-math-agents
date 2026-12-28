import Dec27CRHessianInverse
import Dec27CRHessianScaled

/-! A rational inverse point on a marked triple can always be scaled
    to an integral row. -/
namespace ThreeCubesResearch.CRHessian.Fiber

theorem clear (s : List ℚ) :
    ∃ d : ℤ, d≠0 ∧ ∀ x∈s, ∃ a : ℤ, (d:ℚ)*x=a := by
  induction s with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons x s ih =>
    obtain ⟨d,pd,f⟩ := ih
    have p : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
    refine ⟨d*x.den,mul_ne_zero pd p,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with eq|m
    · subst y
      refine ⟨d*x.num,?_⟩
      push_cast
      linear_combination (d:ℚ)*x.mul_den_eq_num
    · obtain ⟨a,h⟩ := f y m
      refine ⟨x.den*a,?_⟩
      push_cast
      linear_combination (x.den:ℚ)*h

theorem scale_exists (n : ℤ) (h t u z : ℚ)
    (hw : W n h t u=z^2) (hg : G h (C n h t u) (j n h t u)≠0) :
    ∃ a v c r p q w g : ℤ, ∃ d : ℚ, Scaled n a v c r p q w g h t u d := by
  let B := C n h t u
  let J := j n h t u
  let F := P h B J
  let T := Q h B J
  obtain ⟨d,hd,k⟩ := clear [A h t u,u,B,1+J,F/3,T/3,z]
  obtain ⟨a,ea⟩ := k (A h t u) (by simp)
  obtain ⟨v,ev⟩ := k u (by simp)
  obtain ⟨c,ec⟩ := k B (by simp)
  obtain ⟨r,er⟩ := k (1+J) (by simp)
  obtain ⟨p,ep⟩ := k (F/3) (by simp)
  obtain ⟨q,eq⟩ := k (T/3) (by simp)
  obtain ⟨w,ew⟩ := k z (by simp)
  have pd : (d:ℚ)≠0 := by exact_mod_cast hd
  have ep' : (d:ℚ)*F=3*p := by linear_combination 3*ep
  have eq' : (d:ℚ)*T=3*q := by linear_combination 3*eq
  let g := c*(3*q)+r*(3*p)
  have eg : (d:ℚ)^2*G h B J=g := by
    change (d:ℚ)^2*(B*T+(1+J)*F)=_
    unfold g
    push_cast
    rw [←ep',←eq',←ec,←er]
    ring
  have pg : (g:ℚ)≠0 := by rw [←eg];exact mul_ne_zero (pow_ne_zero _ pd) hg
  refine ⟨a,v,c,r,p,q,w,g,d,pd,ea,ev,ec,er,ep',eq',?_,eg,by exact_mod_cast pg⟩
  rw [hw,←mul_pow,ew]

#print axioms clear
#print axioms scale_exists
end ThreeCubesResearch.CRHessian.Fiber
