import Dec30QCJetLow

/-! The last lifts at the boundary and the obstruction to a prime common zero. -/
namespace ThreeCubesResearch.QC

namespace Jet.Boundary

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
variable (H : Boundary A B) {b r : A} {j : ℕ}

theorem high (hj : H.q < j) (e : H.z = b * H.m + H.π ^ j * r) :
    3*j ≤ 4*H.q ∧ H.φ H.m ∣ H.φ r := by
  obtain ⟨d,hd⟩ := H.approximate_cube hj.le e
  have eq := H.eq
  rw [e] at eq
  have h : H.m^2 ∣ H.π ^ (H.q + 2*j) * (H.m * (H.w * b * r^2)) +
      (H.π ^ (3*j) * r^3 + H.π ^ (4*H.q+1) * H.c * d - H.π ^ (4*H.q) * H.n) := by
    refine ⟨-(H.p+b^3*H.m+3*b^2*H.π^j*r-H.π^(3*H.q)*H.c*b^9*H.m),?_⟩
    linear_combination eq - H.π^(3*H.q)*H.c * hd - H.m*b*r^2*H.π^(2*j) * H.h3
  have hq := H.hq
  by_cases hle : 3*j ≤ 4*H.q
  · refine ⟨hle,?_⟩
    have hh : H.π ^ (H.q+2*j+1) ∣
        H.π ^ (3*j) * r^3 + H.π ^ (4*H.q+1) * H.c * d - H.π ^ (4*H.q) * H.n :=
      dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _))
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    have hu := H.strip (a := H.m^2)
      (by rw [map_pow]; exact pow_ne_zero _ H.hm.ne_zero) hh h
    rw [map_pow,map_mul,map_mul,map_mul,map_pow,pow_two] at hu
    obtain ⟨v,hv⟩ := hu
    rw [mul_assoc (H.φ H.m) (H.φ H.m)] at hv
    have hmd : H.φ H.m ∣ H.φ H.w * H.φ b * H.φ r^2 :=
      ⟨v,mul_left_cancel₀ H.hm.ne_zero hv⟩
    rcases H.hm.dvd_or_dvd hmd with hwb|hr
    · obtain ⟨a,ha⟩ := H.approximation hj.le e
      have hpa := congrArg H.φ ha
      rw [map_add,map_mul,map_pow,map_mul,map_pow,H.zero,zero_pow hq.ne',zero_mul] at hpa
      obtain ⟨k,hk⟩ := (H.hm.dvd_or_dvd hwb).resolve_left H.hw
      rw [hk] at hpa
      exact (H.hp₂ ⟨-(H.φ H.m)^2*k^3,by linear_combination hpa⟩).elim
    · exact H.hm.dvd_of_dvd_pow hr
  · exfalso
    have hh : H.π ^ (4*H.q+1) ∣ H.π ^ (3*j) * r^3 + H.π ^ (4*H.q+1) * H.c * d :=
      dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hs := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
    have hu : H.m ∣ H.π ^ (4*H.q) * (-H.n) +
        (H.π ^ (3*j) * r^3 + H.π ^ (4*H.q+1) * H.c * d) := by
      rw [mul_neg,add_comm,← sub_eq_add_neg]
      exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp hs
    have hn := H.strip H.hm.ne_zero hh hu
    rw [map_neg,dvd_neg] at hn
    exact H.hn hn

theorem lift (j : ℕ) (hj : 0 < j) :
    ∃ b r, H.z = b * H.m + H.π ^ j * r := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h0 : j = 0
    · subst j
      exact H.start
    obtain ⟨b,r,he⟩ := ih (by omega)
    have hx := (le_or_gt j H.q).elim (fun e => H.low e he) (fun e => (H.high e he).2)
    obtain ⟨a,ha⟩ := hx
    obtain ⟨s,rfl⟩ := H.onto a
    obtain ⟨t,ht⟩ := (H.hker (r - H.m * s)).mp (by rw [map_sub,map_mul,ha,sub_self])
    exact ⟨b + H.π^j*s,t,by linear_combination he + H.π^j * ht⟩

include H in
theorem impossible : False := by
  have hq := H.hq
  obtain ⟨b,r,hr⟩ := H.lift (2*H.q) (by omega)
  have hh := (H.high (by omega) hr).1
  omega

#print axioms high
#print axioms lift
#print axioms impossible

end Jet.Boundary

end ThreeCubesResearch.QC
