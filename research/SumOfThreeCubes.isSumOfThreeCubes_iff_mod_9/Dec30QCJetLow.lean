import Dec30QCJetBoundary

/-! The first lifts through the ramification index. -/
namespace ThreeCubesResearch.QC

namespace Jet.Boundary

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
variable (H : Boundary A B) {b r : A} {j : ℕ}

theorem low (hj : j ≤ H.q) (e : H.z = b * H.m + H.π ^ j * r) :
    H.φ H.m ∣ H.φ r := by
  have eq := H.eq
  rw [e] at eq
  have hq := H.hq
  have dd : H.π ^ (3*j+1) ∣ -(H.π ^ (4*H.q) * H.n) :=
    dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have he : H.m ∣ H.π ^ (3*j) *
      (r^3 + H.π ^ (3*H.q-3*j) * H.c * H.p^3) + -(H.π ^ (4*H.q) * H.n) := by
    refine ⟨-(H.m * H.p + b^3 * H.m^2 + 3 * b^2 * H.m * H.π^j * r +
      3 * b * (H.π^j)^2 * r^2),?_⟩
    rw [mul_add,← mul_assoc _ _ (H.p^3),← mul_assoc,
      pow_mul_pow_sub H.π (show 3*j ≤ 3*H.q by omega)]
    linear_combination eq
  have hd := H.strip H.hm.ne_zero dd he
  rw [map_add,map_pow,map_mul,map_pow] at hd
  have hp : H.φ H.m ∣ H.φ (H.π ^ (3*H.q-3*j) * H.c) * H.φ H.p ^ 3 :=
    dvd_mul_of_dvd_right (H.hp.trans (dvd_pow_self _ (by decide))) _
  exact H.hm.dvd_of_dvd_pow ((dvd_add_left hp).mp hd)

theorem approximation (hj : H.q ≤ j) (e : H.z = b * H.m + H.π ^ j * r) :
    ∃ d, H.p + b^3 * H.m = H.π ^ H.q * d := by
  have eq := H.eq
  rw [e] at eq
  have h₁ : H.π ^ H.q ∣ (b * H.m + H.π ^ j * r)^3 - (b * H.m)^3 := by
    obtain ⟨v,hv⟩ := pow_dvd_pow H.π hj
    rw [hv]
    refine ⟨v*r*(3*(b*H.m)^2+3*b*H.m*H.π^H.q*v*r+(H.π^H.q*v*r)^2),?_⟩
    ring
  have h₂ : H.π ^ H.q ∣ H.π ^ (4*H.q) * H.n :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h₃ : H.π ^ H.q ∣ H.π ^ (3*H.q) * H.c * H.p^3 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  apply H.saturated (u := H.m^2)
    (by rw [map_pow]; exact pow_ne_zero _ H.hm.ne_zero)
  convert dvd_sub (dvd_sub h₂ h₃) h₁ using 1
  linear_combination eq

theorem approximate_cube (hj : H.q ≤ j) (e : H.z = b * H.m + H.π ^ j * r) :
    ∃ d, H.p^3 + b^9 * H.m^3 = H.π ^ (H.q+1) * d := by
  obtain ⟨a,ha⟩ := H.approximation hj e
  have hq := H.hq
  apply (pow_dvd_pow H.π (show H.q+1 ≤ 2*H.q by omega)).trans
  rw [show H.p = H.π^H.q*a - b^3 * H.m by linear_combination ha]
  refine ⟨H.π^H.q*a^3-3*a^2*b^3*H.m+H.w*a*b^6*H.m^2,?_⟩
  linear_combination H.π^H.q*a*b^6*H.m^2 * H.h3

#print axioms low
#print axioms approximate_cube

end Jet.Boundary

end ThreeCubesResearch.QC
