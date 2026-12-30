import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! A prime in the reduction at the boundary of the disk. -/
namespace ThreeCubesResearch.QC

namespace Jet

structure Boundary (A B : Type*) [CommRing A] [CommRing B] where
  φ : A →+* B
  π : A
  m : A
  p : A
  z : A
  w : A
  c : A
  n : A
  q : ℕ
  hq : 0 < q
  hπ : π ≠ 0
  hker : ∀ a, φ a = 0 ↔ π ∣ a
  onto : Function.Surjective φ
  hm : Prime (φ m)
  hp : φ m ∣ φ p
  hp₂ : ¬ φ m ^ 2 ∣ φ p
  hw : ¬ φ m ∣ φ w
  hn : ¬ φ m ∣ φ n
  h3 : 3 = π ^ q * w
  eq : m^2 * p + z^3 + π^(3*q) * c * p^3 = π^(4*q) * n

namespace Boundary

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
variable (H : Boundary A B)

omit [IsDomain A] [IsDomain B] in
theorem zero : H.φ H.π = 0 := (H.hker _).mpr dvd_rfl

theorem cancel {u v : A} (hu : H.φ u ≠ 0) {i : ℕ}
    (h : u ∣ H.π ^ i * v) : u ∣ v := by
  induction i generalizing v with
  | zero => simpa using h
  | succ i ih =>
    obtain ⟨w,hw⟩ := h
    rw [pow_succ',mul_assoc] at hw
    have ha := congrArg H.φ hw
    rw [map_mul,H.zero,zero_mul,map_mul] at ha
    obtain ⟨s,hs⟩ := (H.hker w).mp ((mul_eq_zero.mp ha.symm).resolve_left hu)
    rw [hs,mul_left_comm u] at hw
    exact ih ⟨_,mul_left_cancel₀ H.hπ hw⟩

theorem saturated {u v : A} (hu : H.φ u ≠ 0) {i : ℕ}
    (h : H.π ^ i ∣ u * v) : H.π ^ i ∣ v := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    obtain ⟨w,hw⟩ := h
    rw [pow_succ',mul_assoc] at hw
    have ha := congrArg H.φ hw
    rw [map_mul,map_mul H.φ H.π,H.zero,zero_mul] at ha
    obtain ⟨s,hs⟩ := (H.hker v).mp ((mul_eq_zero.mp ha).resolve_left hu)
    rw [hs,mul_left_comm u] at hw
    obtain ⟨b,hb⟩ := ih ⟨w,mul_left_cancel₀ H.hπ hw⟩
    rw [hs,hb,pow_succ',← mul_assoc]
    exact dvd_mul_right _ _

theorem strip {a b d : A} {i : ℕ}
    (ha : H.φ a ≠ 0) (hd : H.π ^ (i+1) ∣ d)
    (h : a ∣ H.π ^ i * b + d) : H.φ a ∣ H.φ b := by
  obtain ⟨s,hs⟩ := hd
  rw [hs,pow_succ,mul_assoc,← mul_add] at h
  have hv := map_dvd H.φ (H.cancel ha h)
  rwa [map_add,map_mul,H.zero,zero_mul,add_zero] at hv

omit [IsDomain A] [IsDomain B] in
theorem start : ∃ b r, H.z = b * H.m + H.π ^ 1 * r := by
  have e := congrArg H.φ H.eq
  have hq := H.hq
  rw [map_add,map_add,map_mul,map_pow,map_pow,map_mul,map_mul,map_pow,H.zero,
    zero_pow (show 3*H.q ≠ 0 by omega),zero_mul,zero_mul,add_zero,
    map_mul,map_pow,H.zero,zero_pow (show 4*H.q ≠ 0 by omega),zero_mul] at e
  have h := H.hm.dvd_of_dvd_pow
    ((dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self (H.φ H.m) (by decide : 2 ≠ 0))
      (H.φ H.p))).mp (show H.φ H.m ∣ _ + H.φ H.z ^ 3 by rw [e]; exact dvd_zero _))
  obtain ⟨y,hy⟩ := h
  obtain ⟨b,rfl⟩ := H.onto y
  obtain ⟨r,hr⟩ := (H.hker (H.z - b * H.m)).mp (by rw [map_sub,map_mul,hy,mul_comm,sub_self])
  exact ⟨b,r,by rw [pow_one,← hr]; ring⟩

#print axioms Boundary.start
#print axioms Boundary.strip
#print axioms Boundary.saturated

end Boundary
end Jet

end ThreeCubesResearch.QC
