import Dec26DividePrimitive

/-! A Pell isometry between residual norm equations. The output residual
has the same reduced multiplier. A divisibility condition on V makes
the multiplying pair primitive. -/
namespace ThreeCubesResearch.NormPell
open EisensteinResidual NormDivision QuadraticAlgebra

section Algebra

variable {F : Type*} [CommRing F]

def tangent (n a b : F) := n - b^3 - 3*(a-b)*b^2
def radicand (n a b : F) := 4*(a-b)^3*(n-b^3) - tangent n a b ^2
def quartic (n a b : F) := (n-a*b^2)^2 - 4*b*n*(a-b)^2
def obstruction (P R T E : F) := E*(2*R+T) + 4*P*R*T

theorem quartic_formula (n a b : F) :
    radicand n a b + 4*(n-a^3)*(n-b^3) = 3*quartic n a b := by
  unfold radicand tangent quartic
  ring

theorem obstruction_formula (n a b : F) :
    obstruction (n-a^3) (n-b^3) (tangent n a b) (radicand n a b) =
      9*(n-a*b^2)*quartic n a b - 8*(n-a^3)*(n-b^3)^2 := by
  unfold obstruction radicand tangent quartic
  ring

theorem residual_difference (n a b K W : F) :
    n*W^3-(b*W+(a-b)*K)^3 = (n-a^3)*K^2*W +
      (W-K)*((n-b^3)*W^2 + tangent n a b*K*W + (a-b)^3*K^2) := by
  unfold tangent
  ring

theorem norm_difference (D P R T h K W U V : F) :
    P*((U*K)^2 + D*(V*(2*R*W+K*T))^2) -
      (P*K^2*W+(W-K)*(R*W^2+T*K*W+h^3*K^2)) =
    P*K^2*(U^2-W-D*(4*h^3*R-T^2)*V^2) +
      (K-W+4*D*P*R*V^2)*(R*W^2+T*K*W+h^3*K^2) := by
  ring

theorem norm_homogeneous {n a b D K W U V : F}
    (hU : U^2 = W+D*radicand n a b*V^2)
    (hK : K = W-4*D*(n-a^3)*(n-b^3)*V^2) :
    n*W^3-(b*W+(a-b)*K)^3 =
      (n-a^3)*((U*K)^2 + D*(V*(2*(n-b^3)*W+K*tangent n a b))^2) := by
  rw [residual_difference]
  unfold radicand at hU
  apply sub_eq_zero.mp
  linear_combination -(norm_difference D (n-a^3) (n-b^3) (tangent n a b) (a-b) K W U V)
      - (n-a^3)*K^2*hU - ((n-b^3)*W^2+tangent n a b*K*W+(a-b)^3*K^2)*hK

theorem norm_pell {n a b D K U V : F}
    (hU : U^2 = 1+D*radicand n a b*V^2)
    (hK : K = 1-4*D*(n-a^3)*(n-b^3)*V^2) :
    n-(b+(a-b)*K)^3 =
      (n-a^3)*((U*K)^2 + D*(V*(2*(n-b^3)+K*tangent n a b))^2) := by
  simpa using norm_homogeneous hU hK

theorem bezout_K {D P R T K V B : F}
    (hK : K = 1-4*D*P*R*V^2) (hB : B = V*(2*R+K*T)) :
    IsCoprime K B := by
  refine ⟨1-2*D*P*T*V^2, 2*D*P*V, ?_⟩
  rw [hB,hK]
  ring

theorem bezout_U {D P R T E K U V B G : F}
    (hU : U^2 = 1+D*E*V^2)
    (hK : K = 1-4*D*P*R*V^2) (hB : B = V*(2*R+K*T))
    (hG : G = obstruction P R T E) :
    (G-4*D*E*P*R*T*V^2)*U^2 - D*E^2*V*B = G := by
  rw [hB,hK,hG,hU]
  unfold obstruction
  ring

theorem primitive {D P R T E K U V B G : F}
    (hU : U^2 = 1+D*E*V^2)
    (hK : K = 1-4*D*P*R*V^2) (hB : B = V*(2*R+K*T))
    (hG : G = obstruction P R T E) (hv : G ∣ V) :
    IsCoprime (U*K) B := by
  apply IsCoprime.mul_left _ (bezout_K hK hB)
  obtain ⟨w,hw⟩ := hv
  have eq := bezout_U hU hK hB hG
  refine ⟨U*(1-D*E*w*V*(G-4*D*E*P*R*T*V^2)), D^2*E^3*w*V^2, ?_⟩
  linear_combination hU - D*E*w*V*eq + D*E*V*hw

end Algebra

def phase (A B : ℤ) : Eis := ⟨A+B,2*B⟩

theorem norm_phase (A B : ℤ) : (phase A B).norm = A^2+3*B^2 := by
  rw [norm_formula]
  simp only [phase]
  ring

theorem trace_phase (C : Eis) (A B : ℤ) :
    sum (C*phase A B) = A*sum C + 3*B*(C.re-C.im) := by
  simp only [sum,phase,re_mul,im_mul]
  ring

theorem transfer {n a b m K U V : ℤ} {C : Eis}
    (hC : n-a^3 = m*C.norm)
    (hU : U^2 = 1+3*radicand n a b*V^2)
    (hK : K = 1-12*(n-a^3)*(n-b^3)*V^2) :
    n-(b+(a-b)*K)^3 =
      m*(C*phase (U*K) (V*(2*(n-b^3)+K*tangent n a b))).norm := by
  rw [map_mul,norm_phase,←mul_assoc,←hC]
  exact norm_pell hU (by rw [hK];ring)

theorem preserve {n a b m K U V : ℤ}
    (hc : Core (n-a^3) m)
    (hU : U^2 = 1+3*radicand n a b*V^2)
    (hK : K = 1-12*(n-a^3)*(n-b^3)*V^2) :
    Core (n-(b+(a-b)*K)^3) m := by
  obtain ⟨hr,C,hC⟩ := hc
  exact ⟨hr,_,transfer hC hU hK⟩

theorem hit {n a b m K U V : ℤ} {C L : Eis}
    (hC : n-a^3 = m*C.norm)
    (hU : U^2 = 1+3*radicand n a b*V^2)
    (hK : K = 1-12*(n-a^3)*(n-b^3)*V^2)
    (hL : Primitive L)
    (he : U*K*sum (C*star L) + 3*(V*(2*(n-b^3)+K*tangent n a b))*
      ((C*star L).re-(C*star L).im) = m*L.norm^2) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  have e := transfer hC hU hK
  have h := primitive_hit hL e (by rw [mul_right_comm,trace_phase]; exact he)
  obtain ⟨x,y,hxy⟩ := h.sound
  exact ⟨x,y,_,sub_eq_iff_eq_add.mp hxy⟩

#print axioms quartic_formula
#print axioms obstruction_formula
#print axioms norm_homogeneous
#print axioms norm_pell
#print axioms primitive
#print axioms trace_phase
#print axioms transfer
#print axioms preserve
#print axioms hit

end ThreeCubesResearch.NormPell
