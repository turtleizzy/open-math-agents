import Dec27IDSecantOutput

/-! A prime gap between the two abscissas suffices for an integral
point on the same pair-sum curve. -/
namespace ThreeCubesResearch.ID.Secant

variable {n d a c A B C D : ℤ}

/-- With pair sum -d, the two rational points have (third coordinate,
difference of the first two coordinates) equal to (A/(3a²), B/(9a³))
and (C/c², D/c³), respectively. No integral point is assumed. -/
theorem prime_gap (ht : a*c≠0) (ho : Odd (a*c)) (hd : Odd d)
    (hc : IsCoprime (3*a) c)
    (h₁ : 4*A^3-d*B^2=27*a^6*(4*n+d^3))
    (h₂ : 4*C^3-3*d*D^2=c^6*(4*n+d^3))
    (hp : Prime (A*c^2-3*C*a^2)) (hu : IsCoprime (A*c^2-3*C*a^2) (3*a*c*d)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y= -d := by
  let U := A*c^2
  let V := 3*C*a^2
  let E := B*c^3
  let F := 9*D*a^3
  have hl : 4*U^3-d*E^2=27*(a*c)^6*(4*n+d^3) := by
    unfold U E
    linear_combination c^6*h₁
  have hr : 4*V^3-d*F^2=27*(a*c)^6*(4*n+d^3) := by
    unfold V F
    linear_combination 27*a^6*h₂
  obtain ⟨r,s,he,hf,h⟩ := prime (U:=U) (V:=V) rfl hp hu.of_mul_right_right
    (ordinate_odd hd ho hl) (ordinate_odd hd ho hr) (hl.trans hr.symm)
  have hv : 3*a^2∣V := ⟨C,by unfold V;ring⟩
  have hu' : c^2∣U := ⟨A,by unfold U;ring⟩
  have he' : c^3∣s+(U-V)*r := ⟨B,by rw [←he];unfold E;ring⟩
  have hf' : 9*a^3∣s-(U-V)*r := by
    rcases hf with hh|hh
    · exact ⟨D,by rw [←hh];unfold F;ring⟩
    · exact ⟨-D,by rw [←hh];unfold F;ring⟩
  have h₃ : 4*V^3-d*(s-(U-V)*r)^2=27*(a*c)^6*(4*n+d^3) := by
    rcases hf with hh|hh
    · rwa [←hh]
    · rwa [←hh,neg_sq]
  obtain ⟨x,y,z,hx,hy,-⟩ := integral ht hd hu.of_mul_right_left hc h hv hu' hf' he' h₃
  exact ⟨x,y,z,hx,hy⟩

#print axioms prime_gap

end ThreeCubesResearch.ID.Secant
