import Dec28SASplit

/-! Decomposition of every admissible residue into independent unitary divisors. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r j a b c d : ℤ} {U : Vec ℤ}

def reduceDen (A t : ℤ) := A/(Int.gcd A t:ℤ)

theorem reduceDen_mul (A t : ℤ) : reduceDen A t*(Int.gcd A t:ℤ) = A :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

theorem reduceDen_dvd (A t : ℤ) : reduceDen A t ∣ A :=
  ⟨_,(reduceDen_mul A t).symm⟩

theorem reduceDen_ne (ha : a ≠ 0) (r : ℤ) : reduceDen a r ≠ 0 :=
  left_ne_zero_of_mul (by rw [reduceDen_mul]; exact ha : reduceDen a r*(Int.gcd a r:ℤ) ≠ 0)

theorem reduceDen_iff (ha : a ≠ 0) (r j : ℤ) : a ∣ r*j ↔ reduceDen a r ∣ j := by
  let h : ℤ := Int.gcd a r
  have hne : h ≠ 0 := by unfold h; exact_mod_cast Int.gcd_ne_zero_left (b:=r) ha
  have cp : IsCoprime (reduceDen a r) (r/h) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left ha)
  have he : r/h*h = r := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have e : a ∣ r*j ↔ reduceDen a r ∣ r/h*j := by
    conv_rhs => rw [← mul_dvd_mul_iff_right hne,mul_right_comm (r/h),he]
    rw [show reduceDen a r*h = a from reduceDen_mul a r]
  exact e.trans ⟨cp.dvd_of_dvd_mul_left,fun hd => dvd_mul_of_dvd_right hd _⟩

theorem unitary_factors (ha : a ≠ 0) (cp : IsCoprime a C)
    (h : a ∣ r*(C+r^2)) :
    ∃ b c : ℤ, a=b*c ∧ IsCoprime b c ∧ b ∣ C+r^2 ∧ c ∣ r ∧ IsCoprime b r := by
  have d := (reduceDen_iff ha r _).mp h
  have ht : -C ≡ r^2 [ZMOD reduceDen a r] :=
    Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add,add_comm]; exact d)
  rw [sq r] at ht
  have cr := (cop_mod (cp.of_isCoprime_of_dvd_left (reduceDen_dvd a r)).neg_right ht).of_mul_right_left
  have hr := Int.gcd_dvd_right a r
  exact ⟨_,_,(reduceDen_mul a r).symm,cr.of_isCoprime_of_dvd_right hr,d,hr,cr⟩

namespace Params

variable (p : Params n k C D U)

def u₀ := reduceDen p.u 3

theorem u₀_dvd : p.u₀ ∣ p.u := reduceDen_dvd _ _

theorem u₀_ne : p.u₀ ≠ 0 := reduceDen_ne p.u_ne _

theorem u₀_C : IsCoprime p.u₀ C := by
  have h := p.seed.coprime_C_A
  rw [p.prod_eq] at h
  exact h.of_mul_right_left.symm.of_isCoprime_of_dvd_left p.u₀_dvd

theorem u₀_v : IsCoprime p.u₀ p.v :=
  (p.parts.coprime p.seed).of_isCoprime_of_dvd_left p.u₀_dvd

theorem u₀_iff (r : ℤ) : p.u ∣ 3*r*(C+r^2) ↔ p.u₀ ∣ r*(C+r^2) := by
  rw [mul_assoc]
  exact reduceDen_iff p.u_ne 3 _

theorem reduced_iff (r : ℤ) : A n C D ∣ 3*r ↔ p.u₀ ∣ r ∧ p.v ∣ r := by
  rw [p.prod_eq]
  constructor
  · intro h
    exact ⟨(reduceDen_iff p.u_ne 3 r).mp (dvd_trans (dvd_mul_right ..) h),
      p.v_three.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left ..) h)⟩
  rintro ⟨hu,hv⟩
  exact (p.parts.coprime p.seed).mul_dvd ((reduceDen_iff p.u_ne 3 r).mpr hu)
    (dvd_mul_of_dvd_right hv _)

/-- Choose a shifted factor and a zero factor in each denominator. -/
structure Choice (a b c d : ℤ) : Prop where
  first : p.u₀=a*b
  second : p.v=c*d
  cop₁ : IsCoprime a b
  cop₂ : IsCoprime c d
  split : Split c

def Fits (a b c d r : ℤ) : Prop :=
  D ∣ C+3*r^2 ∧ a ∣ C+r^2 ∧ b ∣ r ∧ c^2 ∣ p.liftTerm r ∧ d ∣ r

theorem choice_iff :
    (∃ Y d : ℤ, ∃ M V : Eis, Row n C D r Y d M V U) ↔
      ∃ a b c d : ℤ, p.Choice a b c d ∧ p.Fits a b c d r := by
  rw [p.local_iff,p.u₀_iff]
  constructor
  · rintro ⟨hr,hu,hv,hL⟩
    obtain ⟨a,b,ha,cp₁,hx,hb,_⟩ := unitary_factors p.u₀_ne p.u₀_C hu
    obtain ⟨c,d,hc,cp₂,hy,hd,cr⟩ := unitary_factors p.v_ne p.v_C hv
    have cv : c ∣ p.v := ⟨d,hc⟩
    have hl := ((cr.pow_left (m:=2)).pow_right (n:=2)).dvd_of_dvd_mul_left
      (dvd_trans (pow_dvd_pow_of_dvd cv 2) hL)
    exact ⟨a,b,c,d,⟨ha,hc,cp₁,cp₂,p.split_of_root cv hy⟩,hr,hx,hb,hl,hd⟩
  rintro ⟨a,b,c,d,S,hr,hx,hb,hL,hd⟩
  have hy := p.liftTerm_root (show c ∣ p.v from ⟨d,S.second⟩) hL
  rw [S.first,S.second]
  refine ⟨hr,?_,?_,?_⟩
  · rw [_root_.mul_comm a]; exact mul_dvd_mul hb hx
  · rw [_root_.mul_comm c]; exact mul_dvd_mul hd hy
  rw [_root_.mul_comm c,mul_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) hL

#print axioms reduceDen_iff
#print axioms unitary_factors
#print axioms reduced_iff
#print axioms choice_iff

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra
