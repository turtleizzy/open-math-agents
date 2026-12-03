import CoprimeTwistCountIntersection

/-! Recover the exact-denominator count on a dilated three-cubes level by
Möbius inversion. When μ(D)=1 the resulting signed test for an integral
point uses only total counts at nontrivially dilated levels. -/
noncomputable section
namespace ThreeCubesResearch.MobiusTwistCountIntersection

open Finset ArithmeticFunction CoprimeTwistCountIntersection
open scoped ArithmeticFunction.Moebius

def content (v : Triple) : ℕ := v.1.natAbs.gcd (v.2.1.natAbs.gcd v.2.2.natAbs)

def total (n H : ℤ) (d : ℕ) : ℤ := (points ((d:ℤ)^3*n) (d*H)).card

def exactCount (n H : ℤ) (D : ℕ) : ℤ :=
  ((points ((D:ℤ)^3*n) (D*H)).filter fun v => D.Coprime (content v)).card

private theorem dvd_content (k : ℕ) (v : Triple) :
    k ∣ content v ↔ (k:ℤ) ∣ v.1 ∧ (k:ℤ) ∣ v.2.1 ∧ (k:ℤ) ∣ v.2.2 := by
  simp only [content,Nat.dvd_gcd_iff,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

private theorem divisible_card (n H : ℤ) {D k : ℕ} (hD : D≠0) (hk : k ∣ D) :
    ((points ((D:ℤ)^3*n) (D*H)).filter (fun v => k ∣ content v)).card =
      (points (((D/k:ℕ):ℤ)^3*n) ((D/k:ℕ)*H)).card := by
  have kp : 0<k := Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hD)
  have kz : 0<(k:ℤ) := by exact_mod_cast kp
  have mulD : (k:ℤ)*((D/k:ℕ):ℤ)=D := by exact_mod_cast Nat.mul_div_cancel' hk
  have scaled (v : Triple) :
      scale k v ∈ points ((D:ℤ)^3*n) (D*H) ↔
      v ∈ points (((D/k:ℕ):ℤ)^3*n) ((D/k:ℕ)*H) := by
    rw [←mulD]
    rcases v with ⟨x,y,z⟩
    simp only [points,scale,mem_filter,mem_product,mem_Icc,mul_assoc,
      neg_mul_eq_mul_neg,mul_le_mul_iff_right₀ kz,mul_pow,←mul_add]
    simp [kp.ne']
  have same : (points ((D:ℤ)^3*n) (D*H)).filter (fun v => k ∣ content v) =
      (points (((D/k:ℕ):ℤ)^3*n) ((D/k:ℕ)*H)).image (scale k) := by
    ext v
    rw [mem_filter,dvd_content,mem_image]
    constructor
    · rcases v with ⟨x,y,z⟩
      rintro ⟨h,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
      exact ⟨(a,b,c),(scaled _).1 h,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨(scaled _).2 h,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
  rw [same,card_image_of_injective]
  rintro ⟨a,b,c⟩ ⟨e,f,g⟩ h
  simpa [scale,kp.ne'] using h

theorem exact_moebius (n H : ℤ) {D : ℕ} (hD : D≠0) :
    exactCount n H D = ∑ k ∈ D.divisors, μ k * total n H (D/k) := by
  let T := points ((D:ℤ)^3*n) (D*H)
  have pointwise (v : Triple) : (if D.Coprime (content v) then (1:ℤ) else 0) =
      ∑ k ∈ D.divisors, if k∣content v then μ k else 0 := by
    have neq : D.gcd (content v) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hD)).ne'
    have hs : D.divisors.filter (fun k => k∣content v) = (D.gcd (content v)).divisors := by
      ext k
      simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hD,neq]
    rw [←sum_filter,hs,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  calc
    exactCount n H D = ∑ v ∈ T,if D.Coprime (content v) then (1:ℤ) else 0 := by
      simp [exactCount,T]
    _ = ∑ v ∈ T,∑ k ∈ D.divisors,if k∣content v then μ k else 0 :=
      sum_congr rfl fun v _ => pointwise v
    _ = ∑ k ∈ D.divisors, μ k * total n H (D/k) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      congr 1
      exact congrArg (fun a : ℕ => (a:ℤ)) (divisible_card n H hD (Nat.mem_divisors.mp hk).1)

theorem total_sub_exact (n H : ℤ) {D : ℕ} (hD : D ≠ 0) (hm : μ D = 1) :
    (points n H).card - exactCount n H D =
      -(∑ k ∈ D.divisors.erase D, μ k * total n H (D/k)) := by
  have mem : D∈D.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hD⟩
  rw [exact_moebius n H hD,←sum_erase_add _ _ mem,hm,Nat.div_self (Nat.pos_of_ne_zero hD)]
  simp only [one_mul,total,Nat.cast_one,one_pow,one_mul]
  ring

theorem point_of_positive (n H : ℤ) {D : ℕ} (hD : D ≠ 0) (hm : μ D = 1)
    (pos : 0 < -(∑ k ∈ D.divisors.erase D, μ k * total n H (D/k))) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧
      -H ≤ x ∧ x ≤ H ∧ -H ≤ y ∧ y ≤ H ∧ -H ≤ z ∧ z ≤ H := by
  rw [←total_sub_exact n H hD hm] at pos
  have he : 0 ≤ exactCount n H D := Int.natCast_nonneg _
  have nn : 0 < (points n H).card := by omega
  obtain ⟨⟨x,y,z⟩, ht⟩ := card_pos.mp nn
  simp only [points,mem_filter,mem_product,mem_Icc] at ht
  exact ⟨x,y,z,ht.2,ht.1.1.1,ht.1.1.2,ht.1.2.1.1,ht.1.2.1.2,
    ht.1.2.2.1,ht.1.2.2.2⟩

end ThreeCubesResearch.MobiusTwistCountIntersection

#print axioms ThreeCubesResearch.MobiusTwistCountIntersection.exact_moebius
#print axioms ThreeCubesResearch.MobiusTwistCountIntersection.total_sub_exact
#print axioms ThreeCubesResearch.MobiusTwistCountIntersection.point_of_positive
