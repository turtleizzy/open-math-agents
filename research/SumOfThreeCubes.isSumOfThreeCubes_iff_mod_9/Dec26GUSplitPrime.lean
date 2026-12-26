import Dec26GUSplitProduct
import Dec26GUTrace

/-! A primitive discriminant test at the complementary cubic n−p³. -/

namespace ThreeCubesResearch.GUSplit

open ThreeCubesResearch.Dec26GU

theorem three_sum {u v : ℤ} (non : ¬ 3 ∣ u*v*(u-v)) : 3 ∣ u+v := by
  have nu : ¬ 3 ∣ u := fun e =>
    non (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
  have nv : ¬ 3 ∣ v := fun e =>
    non (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _)
  have nd : ¬ 3 ∣ u-v := fun e => non (dvd_mul_of_dvd_right e _)
  have hu : u%3=1 ∨ u%3=2 := by omega
  have hv : v%3=1 ∨ v%3=2 := by omega
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> omega

theorem prime_factor {p u v : ℤ} (hp : Prime p) (np : ¬ 3 ∣ p)
    (m3 : ¬ 3 ∣ u*v*(u-v)) (dvl : p ∣ (u+v)*(u-2*v)*(2*u-v)) :
    Source (p^3+u*v*(u-v)) := by
  have cp := Int.prime_three.coprime_iff_not_dvd.mpr np
  have dv := three_sum m3
  rcases hp.dvd_or_dvd dvl with h|h
  · rcases hp.dvd_or_dvd h with h|h
    · exact integral_products rfl (cp.mul_dvd dv h)
    · apply integral_products (b:=p) (u:=-v) (v:=u-v) (by ring)
      rw [show -v+(u-v)=u-2*v by ring]
      exact cp.mul_dvd (by omega) h
  · apply integral_products (b:=p) (u:=v-u) (v:=-u) (by ring)
    rw [show v-u + -u= -(2*u-v) by ring]
    exact cp.mul_dvd (by omega) (dvd_neg.mpr h)

theorem prime_discriminant {n p c l : ℤ} (hp : Prime p) (np : ¬3 ∣ p)
    (m3 : ¬ 3 ∣ n-p^3) (cp : IsCoprime c (n-p^3))
    (eq : (n-p^3)^2+27*p^2*l^2=4*c^3) : Source n := by
  have ds : (27*p*l)^2=4*(3*c)^3-27*(n-p^3)^2 := by linear_combination 27*eq
  obtain ⟨a,b,hc,hm⟩ := primitive_split
    ((Int.prime_three.coprime_iff_not_dvd.mpr m3).mul_left cp) ds
    (fun _ => ⟨p*l,by ring⟩)
  have mul : n-p^3=a*(-b)*(a- -b) := by rw [hm]; unfold prod; ring
  have div : p ∣ (a+ -b)*(a-2*(-b))*(2*a- -b) := by
    apply hp.dvd_of_dvd_pow (n:=2)
    refine ⟨27^2*p*l^2,?_⟩
    rw [hc,hm] at ds
    unfold prod shape at ds
    linear_combination -ds
  have pt := prime_factor hp np (mul ▸ m3 : ¬ 3 ∣ a*(-b)*(a- -b)) div
  rwa [←mul,show p^3+(n-p^3)=n by ring] at pt

#print axioms prime_discriminant

end ThreeCubesResearch.GUSplit
