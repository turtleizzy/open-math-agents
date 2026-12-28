import Dec27IDAffineFamily

/-! A primitive integral output at level 129 k⁴ for an unbounded sequence of k. -/
namespace ThreeCubesResearch.ID.Affine

def x (t : ℤ) := 3*K t*B t + H t*A t
def y (t : ℤ) := 3*K t*(4*B t) + H t*C t
def z (t : ℤ) := 3*K t*(4*B t) + H t*E t

theorem integral (t : ℤ) : x t^3+y t^3+z t^3=129*K t^4 := by
  have h : 129*K t*(K t-2*H t)=27*K t*(129*B t^3) := by rw [link]; ring
  unfold x y z
  rw [(family t).transfer h]
  ring

theorem denominator_two (t : ℤ) :
    (K t*A t)^3+(K t*C t)^3+(K t*E t)^3=8*(129*K t^4) ∧
      (K t*C t)%2=1 ∧ (K t*E t)%2=1 := by
  obtain ⟨hk,hc,he⟩ := odd t
  have hk' : K t%2=1 := by omega
  refine ⟨?_,by rw [Int.mul_emod,hk',hc];decide,by rw [Int.mul_emod,hk',he];decide⟩
  rw [(family t).scaled]
  ring

theorem combination (t : ℤ) : 7*x t-17*(y t+z t) =
    16641*27*B t^3 + K t*(-387*B t-16641) := by
  unfold x y z A C E
  linear_combination 2*H t*side t + 16641*link t

theorem reduced (t : ℤ) (ht : 139534785∣t) :
    IsCoprime (K t) 139534785 := by
  obtain ⟨v,hv⟩ := ht
  have h : IsCoprime (493042873:ℤ) 139534785 :=
    ⟨3782707,-13366106,by norm_num⟩
  rw [show K t=493042873+139534785*(v*tail t) by unfold K;linear_combination tail t*hv]
  exact h.add_mul_left_left _

theorem primitive (t : ℤ) (ht : 139534785∣t) :
    Primitive (x t) (y t) (z t) := by
  have hc := reduced t ht
  have hB : IsCoprime (K t) (B t) :=
    (hc.add_mul_left_right 2).of_isCoprime_of_dvd_right ⟨_,relation t⟩
  have h₁ : IsCoprime (K t) 16641 := hc.of_isCoprime_of_dvd_right (by decide)
  have h₂ : IsCoprime (K t) 27 := hc.of_isCoprime_of_dvd_right (by decide)
  apply primitive_of_coprime (integral t)
  rw [combination]
  exact ((h₁.mul_right h₂).mul_right hB.pow_right).add_mul_left_right _

theorem arbitrarily_large (N : ℕ) :
    ∃ t : ℤ, (N:ℤ)<K t ∧ (129*K t^4)%9=3 ∧
      x t^3+y t^3+z t^3=129*K t^4 ∧ Primitive (x t) (y t) (z t) ∧
      (K t*A t)^3+(K t*C t)^3+(K t*E t)^3=8*(129*K t^4) ∧
      (K t*C t)%2=1 ∧ (K t*E t)%2=1 := by
  let t := (139534785:ℤ)*(N:ℤ)
  have h : (N:ℤ)≤t := by unfold t;omega
  refine ⟨t,h.trans_lt (growth t (by omega)),?_,integral t,
    primitive t (dvd_mul_right ..),denominator_two t⟩
  have hk : K t%3=1 := by have hh := (odd t).1;omega
  have hp : K t^4%3=1 := by
    have hh : K t ≡ 1 [ZMOD 3] := hk
    exact hh.pow 4
  omega

#print axioms integral
#print axioms denominator_two
#print axioms primitive
#print axioms arbitrarily_large

end ThreeCubesResearch.ID.Affine
