import Dec27IDSecantProgression

/-! The congruences at the two denominators, including the extra factor
of three in the difference on the second point. -/
namespace ThreeCubesResearch.ID.Secant

variable {a c d V s : ℤ}

structure Parameters (a c d V s A B C D : ℤ) : Prop where
  first : V-2=c^2*A
  second : V=3*a^2*C
  plus : s-2=c^3*B
  minus : s+2=9*a^3*D
  norm : d*s=3*V^2-6*V+4
  hard : C%3=1
  ramified : 3∣D
  odd : Odd D

theorem odd_factor {x : ℤ} (h : Odd (a*x)) : Odd x := by
  have he := Int.odd_iff.mp h
  apply Int.odd_iff.mpr
  by_contra hx
  have h₂ : 2∣a*x := dvd_mul_of_dvd_right (by omega : 2∣x) _
  omega

theorem norm_odd (hv : Odd V) (he : d*s=3*V^2-6*V+4) : Odd s := by
  apply odd_factor (a:=d)
  have hodd := Int.odd_iff.mp (show Odd (V^2) from hv.pow)
  rw [Int.odd_iff,he]
  omega

theorem parameters (ha : ¬3∣a) (hd : Chosen a c d) (h : Aligned a c d V) :
    ∃ s A B C D : ℤ, Parameters a c d V s A B C D := by
  obtain ⟨s,hs⟩ := h.norm
  obtain ⟨u,hu⟩ := h.right.symm.dvd
  obtain ⟨v,hv⟩ := h.left.symm.dvd
  obtain ⟨i,hi⟩ := hd.right.symm.dvd
  obtain ⟨j,hj⟩ := hd.left.symm.dvd
  let C := a^2+3*a*v
  have hC : V=3*a^2*C := by unfold C;linear_combination hv
  have hF : 27*a^3∣s+2 := by
    have hc : IsCoprime (27*a^3) d := by
      rw [show 27*a^3=(3*a)^3 by ring]
      exact hd.unit.of_mul_left_left.pow_left
    apply hc.dvd_of_dvd_mul_left
    refine ⟨a*C^2-2*v+2*j,?_⟩
    linear_combination -hs+3*(V+3*a^2*C)*hC-6*hv+2*hj
  have hE : c^3∣s-2 := by
    apply (show IsCoprime (c^3) d from hd.unit.of_mul_left_right.pow_left).dvd_of_dvd_mul_left
    refine ⟨3*V*u-2*i,?_⟩
    linear_combination -hs+3*V*hu-2*hi
  obtain ⟨B,hB⟩ := hE
  obtain ⟨k,hk⟩ := hF
  have hD : s+2=9*a^3*(3*k) := by rw [hk];ring
  have hc : C%3=1 := by
    have hq : a^2%3=1 := by
      rw [sq,Int.mul_emod]
      rcases show a%3=1 ∨ a%3=2 by omega with e|e <;> rw [e] <;> decide
    unfold C
    rw [mul_assoc]
    omega
  have ho := Int.odd_iff.mp (norm_odd h.odd hs.symm)
  refine ⟨s,c*u,B,C,3*k,by rw [hu];ring,hC,hB,hD,hs.symm,hc,dvd_mul_right _ _,?_⟩
  apply odd_factor (a:=9*a^3)
  rw [←hD,Int.odd_iff]
  omega

#print axioms parameters

end ThreeCubesResearch.ID.Secant
