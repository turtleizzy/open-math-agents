import Dec27IDSecantAlignment

/-! The two rational points have a common integral level in the class
three modulo nine. -/
namespace ThreeCubesResearch.ID.Secant

variable {a c d V s A B C D n : ℤ}

theorem Parameters.equal (h : Parameters a c d V s A B C D) :
    27*a^6*(4*C^3-3*d*D^2)=c^6*(4*A^3-d*B^2) := by
  calc
    _ = 4*V^3-d*(s+2)^2 := by rw [h.second,h.minus];ring
    _ = 4*(V-2)^3-d*(s-2)^2 := by linear_combination -8*h.norm
    _ = _ := by rw [h.first,h.plus];ring

theorem odd_square {b : ℤ} (hb : Odd b) : b^2%4=1 := by
  obtain ⟨k,rfl⟩ := hb
  rw [show (2*k+1)^2=1+4*(k^2+k) by ring]
  omega

theorem congr_cube {b : ℤ} (hb : b%3=1) : b^3%9=1 := by
  obtain ⟨k,hk⟩ := show 3∣b-1 by omega
  rw [show b=3*k+1 by omega,show (3*k+1)^3=1+9*(k+3*k^2+3*k^3) by ring]
  omega

theorem Parameters.hard_class (h : Parameters a c d V s A B C D)
    (hd : Chosen a c d) (hc : ¬3∣c) (he : 4*C^3-3*d*D^2=c^6*(4*n+d^3)) :
    n%9=3 := by
  have h₁ := congr_cube h.hard
  have h₂ := congr_cube hd.split
  have h₃ : c^6%9=1 := by
    rw [show (6:ℕ)=2*3 by decide,pow_mul]
    apply congr_cube
    rw [sq,Int.mul_emod]
    rcases show c%3=1 ∨ c%3=2 by omega with e|e <;> rw [e] <;> decide
  have h₄ : (3*d*D^2)%9=0 := Int.emod_eq_zero_of_dvd (by
    obtain ⟨k,hk⟩ := h.ramified
    exact ⟨3*d*k^2,by rw [hk];ring⟩)
  have h₅ := congrArg (fun u:ℤ=>u%9) he
  change (4*C^3-3*d*D^2)%9=(c^6*(4*n+d^3))%9 at h₅
  rw [Int.sub_emod,h₄,Int.mul_emod (4:ℤ),h₁,Int.mul_emod (c^6),h₃] at h₅
  omega

theorem Parameters.level (h : Parameters a c d V s A B C D)
    (hd : Chosen a c d) (hc : IsCoprime (3*a) c) (ho : Odd c) (ht : a*c≠0) :
    ∃ n : ℤ, n%9=3 ∧ 4*A^3-d*B^2=27*a^6*(4*n+d^3) ∧
      4*C^3-3*d*D^2=c^6*(4*n+d^3) := by
  let K := 4*C^3-3*d*D^2-c^6*d^3
  have hk : c^6∣K := by
    have hco : IsCoprime (c^6) (27*a^6) :=
      (show IsCoprime (c^6) ((3*a)^6) from hc.symm.pow_left.pow_right).of_isCoprime_of_dvd_right
        ⟨27,by ring⟩
    exact dvd_sub (hco.dvd_of_dvd_mul_left ⟨_,h.equal⟩) (dvd_mul_right _ _)
  have hq : 4∣K := by
    have h₁ := odd_square h.odd
    have h₂ := odd_square hd.odd
    have h₃ := odd_square (show Odd (c^3) from ho.pow)
    have he : (3*D^2+(c^3)^2*d^2)%4=0 := by
      rw [Int.add_emod,Int.mul_emod ((c^3)^2),h₃,h₂]
      omega
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero he
    refine ⟨C^3-d*k,?_⟩
    unfold K
    linear_combination -d*hk
  have hco : IsCoprime 4 (c^6) := (show IsCoprime (2^2:ℤ) (c^6) from
    (odd_coprime ho).symm.pow_left.pow_right)
  obtain ⟨n,hn⟩ := hco.mul_dvd hq hk
  unfold K at hn
  have he : 4*C^3-3*d*D^2=c^6*(4*n+d^3) := by linear_combination hn
  have h₃ : ¬3∣c := fun h₃ => (by decide : ¬(3:ℤ)∣1)
    (hc.isUnit_of_dvd' (dvd_mul_right _ _) h₃).dvd
  refine ⟨n,h.hard_class hd h₃ he,?_,he⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 (right_ne_zero_of_mul ht))
  linear_combination -h.equal+27*a^6*he

#print axioms Parameters.level

end ThreeCubesResearch.ID.Secant
