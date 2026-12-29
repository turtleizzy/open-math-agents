import Dec29BallNormNil

/-! Recovering the linear permutation from the first two coefficients of the product identity. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial
variable {K : Type*} [Field K]

private theorem low {a b c : K}
    (h : (X^3-1) ∣ (C a+C b*X+C c*X^2)) : a=0 ∧ b=0 ∧ c=0 := by
  have he : C a+C b*X+C c*X^2=0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd h hn
    have ht : ((X:K[X])^3-1).natDegree=3 := by
      simpa using (natDegree_X_pow_sub_C (n:=3) (r:=(1:K)))
    rw [ht] at hl
    have hm : (C a+C b*X+C c*X^2).natDegree ≤ 2 := by
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · simp
        · exact natDegree_mul_le.trans (by simp)
      · exact natDegree_mul_le.trans (by simp)
    omega
  have e := congrArg (fun f : K[X] => eval 0 f) he
  simp at e
  subst a
  rw [map_zero] at he
  have hi : (C b+C c*X)*X=0 := by linear_combination he
  have j := (mul_eq_zero.mp hi).resolve_right X_ne_zero
  have k := congrArg (fun f : K[X] => eval 0 f) j
  simp at k
  subst b
  rw [map_zero,zero_add] at j
  exact ⟨rfl,rfl,C_injective (by rw [map_zero]; exact (mul_eq_zero.mp j).resolve_right X_ne_zero)⟩

theorem recover {a b c e f u v d : K} (hd : d≠0)
    (h1 : X^3-1 ∣ X*(C e+C f*X)+C d*(C u+C v*X))
    (h0 : X^3-1 ∣ X*(C a+C b*X+C c*X^2)-(C u+C v*X)^2) :
    u=0 ∧ e= -d*v ∧ f=0 ∧ a=0 ∧ b=v^2 ∧ c=0 := by
  obtain ⟨hi,hj,hf⟩ := low (a:=d*u) (b:=e+d*v) (c:=f) (by
    rw [show C (d*u)+C (e+d*v)*X+C f*X^2 =
      X*(C e+C f*X)+C d*(C u+C v*X) by simp only [map_add,map_mul]; ring]
    exact h1)
  have hu := (mul_eq_zero.mp hi).resolve_left hd
  subst u
  have hz : X^3-1 ∣ C c+C a*X+C (b-v^2)*X^2 := by
    obtain ⟨q,hq⟩ := h0
    refine ⟨q-C c,?_⟩
    simp only [map_zero,map_sub,map_pow] at hq ⊢
    linear_combination hq
  obtain ⟨hc,ha,hb⟩ := low hz
  exact ⟨rfl,by linear_combination hj,hf,ha,sub_eq_zero.mp hb,hc⟩

#print axioms recover

end ThreeCubesResearch.BallNorm
