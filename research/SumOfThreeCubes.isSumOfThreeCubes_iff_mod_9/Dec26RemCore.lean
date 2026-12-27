import Dec26BranchTransfer

/-! Remainders of S V² and S V³ modulo S³ − M. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial Branch

section
variable {R : Type*} [CommRing R]

def second (M a b c s : R) : R :=
  M*(2*a*c+b^2)+s*(a^2+2*M*b*c)+s^2*(2*a*b+M*c^2)

def third (M a b c s : R) : R :=
  3*M*(a^2*c+a*b^2+M*b*c^2)+s*(a^3+M*(6*a*b*c+b^3)+M^2*c^3)+
  3*s^2*(a^2*b+M*(a*c^2+b^2*c))

variable (M a b c s : R)

theorem second_rem :
    s^3-M ∣ s*(a+b*s+c*s^2)^2-second M a b c s :=
  ⟨2*a*c+b^2+2*b*c*s+c^2*s^2, by unfold second; ring⟩

theorem third_rem :
    s^3-M ∣ s*(a+b*s+c*s^2)^3-third M a b c s :=
  ⟨3*(a^2*c+a*b^2)+(6*a*b*c+b^3)*s+3*(a*c^2+b^2*c)*s^2+
    3*b*c^2*(s^3+M)+c^3*(s^4+M*s), by unfold third; ring⟩

theorem cusp (u : R) : s^3-M ∣ 3*s*(6*third M a b c s+u*(s^3-M))^2+
    4*(-3*second M a b c s)^3 := by
  let V := a+b*s+c*s^2
  let D := third M a b c s
  let Z := second M a b c s
  obtain ⟨l,hl⟩ : s^3-M ∣ s*V^2-Z := second_rem M a b c s
  obtain ⟨k,hk⟩ : s^3-M ∣ s*V^3-D := third_rem M a b c s
  change s^3-M ∣ 3*s*(6*D+u*(s^3-M))^2+4*(-3*Z)^3
  refine ⟨3*s*u*(12*D+u*(s^3-M))-108*s*k*(s*V^3+D)+
    108*l*((s*V^2)^2+s*V^2*Z+Z^2),?_⟩
  linear_combination -108*s*(s*V^3+D)*hk+108*((s*V^2)^2+s*V^2*Z+Z^2)*hl

end

noncomputable def Zpoly (M a b c : ℚ) : ℚ[X] :=
  -3*second (C M) (C a) (C b) (C c) X

noncomputable def Dpoly (M a b c : ℚ) : ℚ[X] :=
  6*third (C M) (C a) (C b) (C c) X

variable (M a b c t : ℚ)

theorem Zdeg : (Zpoly M a b c).natDegree≤2 := by
  unfold Zpoly second
  compute_degree!

theorem Ddeg : (Dpoly M a b c).natDegree≤2 := by
  unfold Dpoly third
  compute_degree!

theorem Zeval : (Zpoly M a b c).eval t= -3*second M a b c t := by
  simp [Zpoly,second]

theorem Deval : (Dpoly M a b c).eval t=6*third M a b c t := by
  simp [Dpoly,third]

#print axioms cusp
#print axioms Zdeg
#print axioms Ddeg

end ThreeCubesResearch.CuspRem
