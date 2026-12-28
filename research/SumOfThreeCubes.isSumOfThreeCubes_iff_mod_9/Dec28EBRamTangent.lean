import Dec28EBRamScale

/-! Tangent closure at the original scalar over the ramified levels. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n m : ℤ} {P D : Point ℤ}

theorem content_scale {a : ℤ} (u : 0≤a) (x y z : ℤ) :
    content3 (a*x) (a*y) (a*z)=a*content3 x y z := by
  have h : (a.natAbs:ℤ)=a := by omega
  unfold content3
  rw [Int.gcd_mul_left, Nat.cast_mul,h,Int.gcd_mul_left,Nat.cast_mul,h]

theorem scale_move (n a : ℤ) (P D : Point ℤ) :
    move n (scale a P) D=scale a (move n P D) := by
  funext i
  simp only [move,combine,mix,scale]
  ring

theorem scale_tangent {n a : ℤ} {P D : Point ℤ} (e : mix n P D = 0) :
    mix n (scale a P) D = 0 := by
  simp only [mix,scale] at e ⊢
  linear_combination a^2*e

/-- At levels of exact 3-adic valuation one the scalar is stable
under arbitrary integral tangents at centers of 3-power content. -/
theorem AtScale.tangent (j : Ramified n) (h : AtScale n m P)
    (i : 3∣m) (r s : ℕ) (b : m=3^r) (u : S P≠0) (e : mix n P D=0)
    (g : content3 (P 0) (P 1) (P 2)=3^s) :
    AtScale n m (move n P D) := by
  subst m
  obtain ⟨A,B,h⟩ := h
  have y : S (scale (3^r) P)≠0 := by
    rw [S_scale]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) u
  obtain ⟨X,Y,w⟩ := tangent_content h y (scale_tangent e)
  have p : content3 (scale (3^r) P 0) (scale (3^r) P 1) (scale (3^r) P 2)=3^(r+s) := by
    simp only [scale,content_scale (show (0:ℤ)≤3^r by positivity),g,pow_add]
  have l : (27:ℤ)*(3^(r+s))^6=27^(1+2*(r+s)) := by
    rw [pow_add (27:ℤ) 1,pow_one,pow_mul,show (27:ℤ)^2=3^6 by decide,←pow_mul,←pow_mul]
    rw [Nat.mul_comm 6]
  rw [p,l,scale_move,scale_mul] at w
  exact (AtScale.stable j i (1+2*(r+s))).mp ⟨X,Y,w⟩

theorem AtScale.tangent27 (j : Ramified n) (h : AtScale n 27 P)
    (u : S P≠0) (e : mix n P D=0)
    (g : content3 (P 0) (P 1) (P 2)=1) :
    AtScale n 27 (move n P D) :=
  h.tangent j (by decide) 3 0 (by decide) u e (by simpa using g)

#print axioms AtScale.tangent
#print axioms AtScale.tangent27

end ThreeCubesResearch.FixedGrid
