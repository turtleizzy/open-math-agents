import Dec26AdjFactor

/-! One invertible coefficient and one congruence characterize all
primitive linear multiples of a cubic algebra element. -/
namespace ThreeCubesResearch.NormGrid.Factors

variable {R : Type*} [CommRing R] {n d z : R} {A B : Vec R}

theorem needed (h : mul n A B = lin d z) :
    N n B ∣ d*(adj n B).s-z*(adj n B).t := by
  have e := mult_adjoint n A B
  rw [h] at e
  have et := congrArg Vec.t e
  simp only [lin,mul,sc] at et
  exact ⟨A.t,by linear_combination et⟩

theorem all_three (cp : IsCoprime (adj n B).t (N n B))
    (h : N n B ∣ d*(adj n B).s-z*(adj n B).t) :
    ∃ P, mul n (lin d z) (adj n B) = sc (N n B) P := by
  have e := adj_twice n B
  have es := congrArg Vec.s e
  have et := congrArg Vec.t e
  let a := adj n B
  change n*a.t^2-a.r*a.s=N n B*B.s at es
  change a.s^2-a.r*a.t=N n B*B.t at et
  obtain ⟨l,hl⟩ := h
  change d*a.s-z*a.t=N n B*l at hl
  have hr : N n B ∣ d*n*a.t-z*a.r := by
    apply cp.symm.dvd_of_dvd_mul_left
    refine ⟨d*B.s+a.r*l,?_⟩
    change a.t*(d*n*a.t-z*a.r)=_
    linear_combination d*es+a.r*hl
  have hs : N n B ∣ d*a.r-z*a.s := by
    apply cp.symm.dvd_of_dvd_mul_left
    refine ⟨a.s*l-d*B.t,?_⟩
    change a.t*(d*a.r-z*a.s)=_
    linear_combination a.s*hl-d*et
  obtain ⟨u,hu⟩ := hr
  obtain ⟨v,hv⟩ := hs
  refine ⟨⟨u,v,l⟩,?_⟩
  change mul n (lin d z) a=_
  apply Vec.ext <;> simp only [lin,mul,sc]
  · linear_combination hu
  · linear_combination hv
  · linear_combination hl

theorem divide [IsDomain R] (hne : N n B ≠ 0) (cp : IsCoprime (adj n B).t (N n B))
    (h : N n B ∣ d*(adj n B).s-z*(adj n B).t) :
    ∃ A, mul n A B = lin d z := by
  obtain ⟨A,ha⟩ := all_three cp h
  have e : sc (N n B) (mul n A B) = sc (N n B) (lin d z) := by
    rw [←mul_sc,←ha,adj_cancel]
  exact ⟨A,Vec.ext (mul_left_cancel₀ hne (congrArg Vec.r e))
    (mul_left_cancel₀ hne (congrArg Vec.s e)) (mul_left_cancel₀ hne (congrArg Vec.t e))⟩

theorem linear_iff [IsDomain R] (hne : N n B ≠ 0) (hd : IsCoprime d z) :
    (∃ A, mul n A B = lin d z) ↔
    IsCoprime (adj n B).t (N n B) ∧ N n B ∣ d*(adj n B).s-z*(adj n B).t := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨cp_adj h hd,needed h⟩
  · exact fun h => divide hne h.1 h.2

theorem cyclic_iff [IsDomain R] (hne : N n B ≠ 0) :
    (∃ z A, mul n A B = lin 1 z) ↔ IsCoprime (adj n B).t (N n B) := by
  constructor
  · rintro ⟨z,A,h⟩
    exact cp_adj h isCoprime_one_left
  · intro cp
    obtain ⟨a,b,e⟩ := cp
    refine ⟨a*(adj n B).s,divide hne ⟨a,b,e⟩ ?_⟩
    refine ⟨b*(adj n B).s,?_⟩
    linear_combination -(adj n B).s*e

theorem all_roots [IsDomain R] {z₀ : R} (hne : N n B ≠ 0)
    (h₀ : mul n A B = lin 1 z₀) :
    (∃ P, mul n P B = lin d z) ↔ N n B ∣ d*z₀-z := by
  have cp := cp_adj h₀ isCoprime_one_left
  constructor
  · rintro ⟨P,h⟩
    apply cp.symm.dvd_of_dvd_mul_right
    rw [show (d*z₀-z)*(adj n B).t =
      (d*(adj n B).s-z*(adj n B).t)-d*(1*(adj n B).s-z₀*(adj n B).t) by ring]
    exact dvd_sub (needed h) (dvd_mul_of_dvd_right (needed h₀) _)
  · intro hv
    apply divide hne cp
    rw [show d*(adj n B).s-z*(adj n B).t =
      d*(1*(adj n B).s-z₀*(adj n B).t)+(d*z₀-z)*(adj n B).t by ring]
    exact dvd_add (dvd_mul_of_dvd_right (needed h₀) _) (dvd_mul_of_dvd_left hv _)

#print axioms linear_iff
#print axioms cyclic_iff
#print axioms all_roots
end ThreeCubesResearch.NormGrid.Factors
