import Dec26RSBicubicNormal

/-! The hard residue classes and a specialization attaining any
prescribed denominator prime to three (with varying level). -/
namespace ThreeCubesResearch.RaySufficiency.Bicubic

private theorem mod_cube {x a : ℤ} (h : 3 ∣ x-a) : 9 ∣ x^3-a^3 := by
  obtain ⟨u,hu⟩ := h
  rw [show x=a+3*u by omega]
  exact ⟨u*(a^2+3*a*u+3*u^2),by ring⟩

theorem hard {p q r s x y z : ℤ} (hp : 9 ∣ p-5*q) (hr : 3 ∣ r-s)
    (hx : X p q r s=3*x) (hy : Y p q r s=3*y) (hz : Z p q r s=3*z) :
    9 ∣ F x y z-3*(s*q^2)^3 := by
  obtain ⟨h,hh⟩ := hp
  obtain ⟨j,hj⟩ := hr
  unfold X at hx
  unfold Y at hy
  unfold Z A at hz
  rw [show p=5*q+9*h by omega, show r=s+3*j by omega] at hx hy hz
  have ex : 3 ∣ x-s*q^2 := by
    refine ⟨-27*h^2*j-9*h^2*s-30*h*j*q-8*h*q*s-8*j*q^2-2*q^2*s,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination -hx
  have ey : 3 ∣ y-s*q^2 := by
    refine ⟨-9*h^2*s-6*h*j*q-10*h*q*s-3*j*q^2-3*q^2*s,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination -hy
  have ez : 3 ∣ z-s*q^2 := by
    refine ⟨27*h^2*j+9*h^2*s+30*h*j*q+11*h*q*s+8*j*q^2+3*q^2*s,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination -hz
  rw [show F x y z-3*(s*q^2)^3 =
      (x^3-(s*q^2)^3)+(y^3-(s*q^2)^3)+(z^3-(s*q^2)^3) by unfold F; ring]
  exact dvd_add (dvd_add (mod_cube ex) (mod_cube ey)) (mod_cube ez)

theorem prescribed (d : ℤ) (hd : 3 ∣ d-1) :
    ∃ u v w x y z : ℤ,
      IsCoprime d u ∧ Primitive u v w ∧ Primitive x y z ∧
      F u v w = d^3*F x y z ∧
      3*x=d*(d+2) ∧ 3*y=2*d+1 ∧ 3*z=d*(2*d+1) ∧
      (9 ∣ d-1 → 9 ∣ F x y z-3) := by
  have pq : IsCoprime d (d+1) := ⟨-1,1,by ring⟩
  have hpq : 3 ∣ d+(d+1) := by omega
  have a : A d (d+1) 1 1=d := by unfold A; ring
  have b : B d (d+1) 1 1=1 := by unfold B; ring
  obtain ⟨u,v,w,x,y,z,_,_,_,hx,hy,hz,c,cu,cx,e⟩ :=
    normal (r:=1) (s:=1) pq hpq
      (by rw [b]; exact isCoprime_one_right)
      (by rw [show d-(d+1)= -1 by ring]; exact IsCoprime.neg_right isCoprime_one_right)
      (by rw [b]; exact isCoprime_one_left)
  rw [a,b,one_pow,mul_one] at c e
  refine ⟨u,v,w,x,y,z,c,cu,cx,e,?_,?_,?_,?_⟩
  · rw [← hx]; unfold X; ring
  · rw [← hy]; unfold Y; ring
  · rw [← hz]; unfold Z; rw [a]; ring
  intro h
  have h' := hard (by omega) (by omega) hx hy hz
  have hq : 3 ∣ 1*(d+1)^2-1 := by
    rw [show 1*(d+1)^2-1=(d-1)*(d+3)+3 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_refl _)
  have h'' := mod_cube hq
  rw [one_pow] at h''
  omega

#print axioms hard
#print axioms prescribed
end ThreeCubesResearch.RaySufficiency.Bicubic
