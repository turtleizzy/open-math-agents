import Dec30NXKJet

/-! The lifted chart and the value constraint associated to a vanishing sum difference modulo nine. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

variable {x y z : ℤ[X]}

theorem parameter (e : phi x y z=3*X^3) (h : (red z).eval 0≠0)
    (hx : red x≠0) :
    ∃ p q i j k : ℤ[X], x=U p q+3*i ∧ y=V p q+3*j ∧ z=W p q+3*k ∧
      X^3=divided (red p) (red q) (red i) (red j) (red k) := by
  have r : phi (red x) (red y) (red z) = 0 := by
    have v := congrArg red e
    unfold phi at v ⊢
    simpa only [map_add,map_mul,map_pow,map_ofNat,zeroF,zero_mul] using v
  obtain ⟨P,Q,ha,hb,hc⟩ := chart r hx (primitive e h)
  obtain ⟨p,rfl⟩ := onto P
  obtain ⟨q,rfl⟩ := onto Q
  obtain ⟨i,hi⟩ := kernel (p:=x-U p q) (by simp [U,ha])
  obtain ⟨j,hj⟩ := kernel (p:=y-V p q) (by simp [V,hb])
  obtain ⟨k,hk⟩ := kernel (p:=z-W p q) (by simp [W,hc])
  have l : x=U p q+3*i := by linear_combination hi
  have m : y=V p q+3*j := by linear_combination hj
  have n : z=W p q+3*k := by linear_combination hk
  refine ⟨p,q,i,j,k,l,m,n,?_⟩
  rw [l,m,n,lift] at e
  have d := congrArg red (mul_left_cancel₀ (show (3:ℤ[X])≠0 by norm_num) e).symm
  unfold divided polar core phi U V W at d ⊢
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg,red_X] using d

theorem values {x y z p q i j k : ℤ} (a : x=U p q+3*i) (b : y=V p q+3*j)
    (c : z=W p q+3*k) (h : 9 ∣ x+y+z-3*x) :
    3 ∣ q ∧ 3 ∣ i+j+k := by
  have l : x+y+z=q^3-3*p^3+3*(i+j+k) := by
    linear_combination a+b+c+sum p q
  obtain ⟨s,hs⟩ := h
  have q3 : 3 ∣ q^3 := ⟨3*s+x+p^3-(i+j+k),by linear_combination hs-l⟩
  have q1 := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow q3
  refine ⟨q1,?_⟩
  obtain ⟨r,rfl⟩ := q1
  have e : x+p^3=3*(-3*p*r^2+2*p^2*r+i) := by
    unfold U at a
    linear_combination a
  exact ⟨s-3*p*r^2+2*p^2*r+i-3*r^3,by
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by norm_num)
    linear_combination hs-l+3*e⟩

#print axioms parameter
#print axioms values
end Klein

end ThreeCubesResearch.NX
