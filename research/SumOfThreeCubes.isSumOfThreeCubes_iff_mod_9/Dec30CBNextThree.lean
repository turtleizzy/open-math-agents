import Dec30CBNextScalar

/-! The extracted norm is twelve modulo twenty-seven and its three weighted coordinates are cubes modulo nine. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

variable {s t u v x y : ℤ}

/-- The norm of s³ − 4t³ + 2t³√6. -/
def sextic (s t : ℤ) := s^6 - 8*s^3*t^3 - 8*t^6

theorem as_norm (s t : ℤ) : sextic s t = N (s^3-4*t^3) (2*t^3) := by
  unfold sextic N
  ring

theorem Break.norm (h : Break (s^3-4*t^3) (2*t^3) u v x y) :
    sextic s t=(N u v)^3 * N x y := by
  rw [as_norm,h.re,h.im]
  unfold N realCube imagCube
  ring

theorem cubed (h : s%3=1) : 9 ∣ s^3-1 := by
  obtain ⟨r,z⟩ : 3 ∣ s-1 := by omega
  rw [show s=1+3*r by omega]
  exact ⟨r+3*r^2+3*r^3,by ring⟩

theorem residue (hs : s%3=1) (ht : t%3=1) : 27 ∣ sextic s t-12 := by
  obtain ⟨a,j⟩ := cubed hs
  obtain ⟨b,k⟩ := cubed ht
  rw [show sextic s t=(s^3)^2-8*s^3*t^3-8*(t^3)^2 by unfold sextic;ring,
    show s^3=1+9*a by omega, show t^3=1+9*b by omega]
  exact ⟨-1-2*a-8*b+3*a^2-24*a*b-24*b^2,by ring⟩

theorem alternatives (u v : ℤ) :
    9 ∣ (N u v)^3 ∨
    (9 ∣ (N u v)^3-1 ∧ 9 ∣ (realCube u v)^2-1 ∧ 9 ∣ imagCube u v) := by
  have test : ∀ a b : ZMod 9, (a^2-6*b^2)^3=0 ∨
      ((a^2-6*b^2)^3-1=0 ∧ (a^3+18*a*b^2)^2-1=0 ∧ 3*a^2*b+6*b^3=0) := by
    decide +kernel
  have lift {k : ℤ} (h : (k:ZMod 9)=0) : 9 ∣ k := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h
  rcases test u v with i|⟨j,k,l⟩
  · exact .inl (lift (by unfold N;push_cast;exact i))
  exact .inr ⟨lift (by unfold N;push_cast;exact j),
    lift (by unfold realCube;push_cast;exact k),lift (by unfold imagCube;push_cast;exact l)⟩

theorem Break.conditions (h : Break (s^3-4*t^3) (2*t^3) u v x y)
    (hs : s%3=1) (ht : t%3=1) :
    27 ∣ N x y-12 ∧ 9 ∣ A x y-1 ∧ 9 ∣ B y-1 ∧ 9 ∣ C x y-1 := by
  obtain ⟨j,e⟩ := residue hs ht
  rw [h.norm] at e
  rcases alternatives u v with a|⟨⟨k,d⟩,⟨b,i⟩,c⟩
  · obtain ⟨q,t⟩ := a
    rw [t,mul_assoc] at e
    omega
  refine ⟨⟨j-4*k-9*j*k+3*k^2*N x y,?_⟩,?_⟩
  · linear_combination (1-9*k)*e-(1-9*k)*N x y*d
  obtain ⟨m,g⟩ := cubed hs
  obtain ⟨n,l⟩ := cubed ht
  obtain ⟨r,z⟩ := c
  let p := m-r*(2*x+6*y)
  let q := 2*n-r*x
  let f := x+2*y
  let R := realCube u v
  have a₀ : R*f=1+9*p := by
    unfold R p f
    linear_combination g-h.re-2*h.im-(2*x+6*y)*z
  have b₀ : R*y=2+9*q := by
    unfold R q
    linear_combination 2*l-h.im-x*z
  have i' : R^2-1=9*b := i
  refine ⟨⟨2*p+9*p^2-b*f^2,?_⟩,⟨-1-8*q-18*q^2+2*b*y^2,?_⟩,
    ⟨-1-4*q-8*p-36*p*q+4*b*f*y,?_⟩⟩
  · change f^2-1=_
    linear_combination (R*f+1+9*p)*a₀-f^2*i'
  · unfold B
    linear_combination -2*(R*y+2+9*q)*b₀+2*y^2*i'
  change -4*f*y-1=_
  linear_combination -4*R*y*a₀-4*(1+9*p)*b₀+4*f*y*i'

#print axioms residue
#print axioms Break.conditions

end Extract

end ThreeCubesResearch.Bridge
