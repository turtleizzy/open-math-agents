import Dec29SevenChart

/-! The three numerators used to choose the algebraic local directions have no
primitive integral relation. -/
namespace ThreeCubesResearch.ICN.Algebraic

open Stride Splice QuadLift Seven

theorem triangular {p a b c d e f u v w : ℤ}
    (hp : Prime p) (ha : ¬p ∣ a) (hc : ¬p ∣ 2*c) (hf : ¬p ∣ d*f^2)
    (rel : ∀ s : ℤ, p ∣ u*(a*s^6) + v*(b*s^6+c*s^3) + w*(d*(s^3*e-f)^2)) :
    p ∣ u ∧ p ∣ v ∧ p ∣ w := by
  have h₀ : p ∣ w*(d*f^2) := by simpa using rel 0
  have hw := (hp.dvd_or_dvd h₀).resolve_right hf
  have h (s : ℤ) : p ∣ u*(a*s^6) + v*(b*s^6+c*s^3) :=
    (dvd_add_left (dvd_mul_of_dvd_left hw _)).mp (rel s)
  have h₁ : p ∣ v*(2*c) := by
    rw [show v*(2*c) =
      (u*(a*1^6)+v*(b*1^6+c*1^3))-(u*(a*(-1)^6)+v*(b*(-1)^6+c*(-1)^3)) by ring]
    exact dvd_sub (h 1) (h (-1))
  have hv := (hp.dvd_or_dvd h₁).resolve_right hc
  have h₂ : p ∣ u*a := by
    have t : p ∣ u*a+v*(b+c) := by simpa using h 1
    exact (dvd_add_left (dvd_mul_of_dvd_left hv _)).mp t
  exact ⟨(hp.dvd_or_dvd h₂).resolve_right ha,hv,hw⟩

theorem chart_independent {n D p u v w : ℤ} {A : Vec}
    (good : Good n D A) (hp : Prime p) (hd : p ∣ D)
    (ha : ¬p ∣ 9*A 0^2*mass A^3)
    (hc : ¬p ∣ 2*(6*n*A 0^6*mass A^2))
    (hf : ¬p ∣ A 2^2*(n*(A 0^2)^3)^2)
    (rel : ∀ s : ℤ, u*polar (axis n D A) (point n D A s) +
        v*polar (QuadLift.base A) (point n D A s) + w*(point n D A s 2)^2 = 0) :
    p ∣ u ∧ p ∣ v ∧ p ∣ w := by
  apply triangular (b:=3*mass A^2*cube (QuadLift.base A))
    (e:=cube (QuadLift.base A)) hp ha hc hf
  intro s
  have t := (((chart_first good s).mul_left u).add
    ((chart_second good s).mul_left v)).add ((chart_third n D s A).mul_left w)
  rw [rel] at t
  have q := Int.modEq_iff_dvd.mp t
  rw [sub_zero] at q
  exact dvd_trans hd q

#print axioms triangular
#print axioms chart_independent

end ThreeCubesResearch.ICN.Algebraic
