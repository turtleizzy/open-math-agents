import Dec26GUFlexPencil

/-! Absorb the numerator of the ratio into a primitive rational
direction. This strengthens the square divisibility to a cube. -/
namespace ThreeCubesResearch.GUFlex

structure Direction (P Q b : ℤ) : Prop where
  np : P≠0
  nb : b≠0
  cp : IsCoprime P b
  gap : P^2+P*Q+Q^2=b^2

variable {s x D A d b X Y R e n q B m r u t P Q : ℤ}

theorem Direction.cpB (p : Direction P Q b) : IsCoprime (2*P+Q) b :=
  (gap_cp (M:=b) (by linear_combination p.gap) p.cp id).2.1

private theorem divide_gap {g : ℤ} (ng : g≠0) (e : (g*P)^2+g*P*Y+Y^2=(g*b)^2) :
    ∃ Q : ℤ, Y=g*Q ∧ P^2+P*Q+Q^2=b^2 := by
  have nh : (g:ℚ)≠0 := by exact_mod_cast ng
  have eq : (Y/(g:ℚ))^2+P*(Y/(g:ℚ))+((P^2-b^2:ℤ):ℚ)=0 := by
    have h : ((g:ℚ)*P)^2+g*P*Y+(Y:ℚ)^2=(g*b)^2 := by exact_mod_cast e
    push_cast
    field_simp
    linear_combination h
  obtain ⟨Q,hQ⟩ := monic eq
  rw [eq_div_iff nh,mul_comm] at hQ
  have hy : Y=g*Q := by exact_mod_cast hQ.symm
  refine ⟨Q,hy,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ng)
  rw [hy] at e
  linear_combination e

theorem Seed.direction (p : Seed A d b X Y) :
    ∃ g P Q v : ℤ, Direction P Q v ∧ g≠0 ∧ X=g*P ∧ Y=g*Q ∧ b*A=g*v := by
  obtain ⟨g,P,v,c,hx,hv⟩ := Dec26GU.normalize X (b*A)
  have ne := hx.symm.trans_ne p.nx
  have ng := left_ne_zero_of_mul ne
  obtain ⟨Q,hy,eq⟩ := divide_gap (P:=P) (b:=v) (Y:=Y) ng
    (by rw [←hx,←hv];linear_combination p.gap)
  have nv := right_ne_zero_of_mul (hv.symm.trans_ne (mul_ne_zero p.nb.ne' p.na))
  exact ⟨g,P,Q,v,⟨right_ne_zero_of_mul ne,nv,c,eq⟩,ng,hx,hy,hv⟩


theorem Hit.direction (p : Hit s x D A d b X Y R) :
    ∃ P Q v z H : ℤ, Direction P Q v ∧ x=d*z ∧ D=A*z ∧ s*P=d^3*H ∧
      v*z+(2*P+Q)*z+H*A^2=0 := by
  obtain ⟨g,P,Q,v,dir,ng,hX,hY,hv⟩ := p.toSeed.direction
  have dx : d∣x := p.ad.symm.dvd_of_dvd_mul_right ⟨D,by linear_combination -p.ratio⟩
  obtain ⟨z,hx⟩ := dx
  have hD : D=A*z := by
    apply mul_left_cancel₀ p.nd.ne'
    linear_combination p.ratio+A*hx
  have hl := p.line
  have hm := p.multiple
  rw [hx,hD,hX,hY] at hl
  rw [hX] at hm
  have eq : v*d^3*z+(2*P+Q)*d^3*z+s*P*A^2=0 := by
    apply mul_left_cancel₀ ng
    linear_combination d^2*hl-d^3*z*hv+A^2*hm
  have dv : d^3∣s*P := by
    apply (show IsCoprime (d^3) (A^2) from p.ad.symm.pow).dvd_of_dvd_mul_right
    exact ⟨-v*z-(2*P+Q)*z,by linear_combination eq⟩
  obtain ⟨H,hH⟩ := dv
  refine ⟨P,Q,v,z,H,dir,hx,hD,hH,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 p.nd.ne')
  linear_combination eq-A^2*hH

#print axioms Direction.cpB
#print axioms Hit.direction

end ThreeCubesResearch.GUFlex
