import Dec26GUShanksGlobal

/-! Simultaneous square lifts at two and three in the fixed-level sequence. -/
namespace ThreeCubesResearch.GUShanks

private theorem two_lift {m : ℤ} (hm : m%8=1) (k : ℕ) :
    ∃ x u : ℤ, m-x^2=2^k*8*u ∧ 2∣1-x := by
  induction k with
  | zero => exact ⟨1,(m-1)/8,by norm_num;omega,by decide⟩
  | succ k ih =>
    obtain ⟨x,u,e,v,hv⟩ := ih
    refine ⟨x+2^k*4*u,(v-2^k*u)*u,?_,⟨v-2^k*2*u,by linear_combination hv⟩⟩
    rw [pow_succ]
    linear_combination e+2^k*8*u*hv

private theorem three_lift {m : ℤ} (hm : m%3=1) (k : ℕ) :
    ∃ x u : ℤ, m-x^2=3^k*3*u ∧ 3∣1-2*x := by
  induction k with
  | zero => exact ⟨-1,(m-1)/3,by norm_num;omega,by decide⟩
  | succ k ih =>
    obtain ⟨x,u,e,v,hv⟩ := ih
    refine ⟨x+3^k*3*u,(v-3^k*u)*u,?_,⟨v-3^k*2*u,by linear_combination hv⟩⟩
    rw [pow_succ]
    linear_combination e+3^k*3*u*hv

private theorem third_modulus {m : ℤ} (hm : m%3=1 ∨ m%27=9) (k : ℕ) :
    ∃ x : ℤ, m ≡ x^2 [ZMOD 3^k] := by
  rcases hm with hm|hm
  · obtain ⟨x,u,e,_⟩ := three_lift hm k
    exact ⟨x,Int.modEq_iff_dvd.mpr ⟨-3*u,by linear_combination -e⟩⟩
  obtain ⟨x,u,e,_⟩ := three_lift (show (m/9)%3=1 by omega) k
  have h : m=9*(m/9) := by omega
  exact ⟨3*x,Int.modEq_iff_dvd.mpr ⟨-27*u,by linear_combination -9*e-h⟩⟩

variable {n d g R L m : ℤ}

theorem Supply.lift (o : Supply n d g R L m) (k : ℕ) :
    ∃ x : ℤ, m ≡ x^2 [ZMOD 6^k] := by
  obtain ⟨x,u,e,_⟩ := two_lift o.two k
  obtain ⟨y,h⟩ := third_modulus o.three k
  have c : IsCoprime ((2:ℤ)^k) (3^k) :=
    (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow
  obtain ⟨a,b,f⟩ := c
  let z := y*a*2^k+x*b*3^k
  have hx : z ≡ x [ZMOD 2^k] :=
    Int.modEq_iff_dvd.mpr ⟨(x-y)*a,by unfold z; linear_combination -x*f⟩
  have hy : z ≡ y [ZMOD 3^k] :=
    Int.modEq_iff_dvd.mpr ⟨(y-x)*b,by unfold z; linear_combination -y*f⟩
  have hm : m ≡ x^2 [ZMOD 2^k] := Int.modEq_iff_dvd.mpr ⟨-8*u,by linear_combination -e⟩
  refine ⟨z,Int.modEq_iff_dvd.mpr ?_⟩
  rw [show (6:ℤ)=2*3 by decide,mul_pow]
  exact (show IsCoprime ((2:ℤ)^k) (3^k) from ⟨a,b,f⟩).mul_dvd (Int.modEq_iff_dvd.mp (hm.trans (hx.pow 2).symm))
    (Int.modEq_iff_dvd.mp (h.trans (hy.pow 2).symm))

#print axioms Supply.lift
end ThreeCubesResearch.GUShanks
