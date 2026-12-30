import Dec30QCRotateShift
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum

/-! The six fixed sections attaining the optimal width at three. -/
namespace ThreeCubesResearch.QC

namespace Rotate

def Good (y k : ℤ) : Prop :=
  den y (3*k) ≠ 0 ∧ ∃ d i j l : ℤ, ¬3∣d ∧
    d*left y (3*k) = i*den y (3*k) ∧
    d*right y (3*k) = j*den y (3*k) ∧
    d*third y (3*k) = l*den y (3*k)

private theorem times {a b : ℤ} (ha : ¬3∣a) (hb : ¬3∣b) : ¬3 ∣ a*b :=
  fun h => (Int.prime_three.dvd_or_dvd h).elim ha hb

private theorem power {a : ℤ} (i : ℕ) (ha : ¬3∣a) : ¬3 ∣ a^i :=
  mt Int.prime_three.dvd_of_dvd_pow ha

private theorem get_y {y k : ℤ} (h : Good y k) : y % 3 = 1 := by
  obtain ⟨_,d,i,_,_,hd,hx,_⟩ := h
  have hq : 3 ∣ den y (3*k) := by
    unfold den
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
  have hu : 3 ∣ d*left y (3*k) := by rw [hx]; exact dvd_mul_of_dvd_right hq _
  have hh := (Int.prime_three.dvd_or_dvd hu).resolve_left hd
  rw [first_step] at hh
  have ht : 3 ∣ (2*y^3+1)^3 := by omega
  have hv := Int.prime_three.dvd_of_dvd_pow ht
  have hc : 3 ∣ y^3-y := by
    rw [show y^3-y = y*(y-1)*(y+1) by ring]
    have hc' : 3 ∣ y ∨ 3 ∣ y-1 ∨ 3 ∣ y+1 := by omega
    rcases hc' with h₀|h₁|h₂
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₀ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁ _) _
    · exact dvd_mul_of_dvd_right h₂ _
  omega

private theorem lift {y : ℤ} (hy : y % 3 = 1) :
    ∃ u : ℤ, y^3 = 1+9*u ∧ 9 ∣ y-1-3*u := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, y = 1+3*a := ⟨y/3, by omega⟩
  refine ⟨a+3*a^2+3*a^3, ?_, -(a^2+a^3), ?_⟩ <;> ring

private theorem get_k {y k u : ℤ} (h : Good y k) (hy : y^3 = 1+9*u) :
    3 ∣ k+1 := by
  obtain ⟨_,d,i,_,_,hd,hx,_⟩ := h
  obtain ⟨hq,hl⟩ := middle y u k hy
  rw [hl,hq] at hx
  have he : d*(k+1)^3 = 3*(d*midLeft u k - i*(2*y^2*midDen u k)) := by
    apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by norm_num)
    linear_combination -hx
  have hu : 3 ∣ d*(k+1)^3 := ⟨_, he⟩
  exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd hu).resolve_left hd)

private theorem unit_l (u v : ℤ) : (¬3 ∣ endL u v) ↔ 3 ∣ u-v := by
  unfold endL
  have hsq : 3 ∣ (u-v)^2-1 ↔ ¬3 ∣ u-v := by
    rw [show (u-v)^2-1 = (u-v-1)*(u-v+1) by ring]
    constructor
    · intro h
      rcases Int.prime_three.dvd_or_dvd h with h₁ | h₂ <;> omega
    · intro h
      have hx : 3 ∣ u-v-1 ∨ 3 ∣ u-v+1 := by omega
      exact hx.elim (fun ha => dvd_mul_of_dvd_left ha _) (fun hb => dvd_mul_of_dvd_right hb _)
  omega

private theorem unit_q {y u v : ℤ} (hy : y % 3 = 1) :
    (¬3 ∣ endQ y u v) ↔ 3 ∣ u-v := by
  unfold endQ
  rw [← unit_l]
  exact ⟨fun h ha => h (dvd_mul_of_dvd_right ha _),
    times (times (by norm_num) (power 2 (by omega)))⟩

private theorem unit_pair (u v : ℤ) : ¬3 ∣ endX u v + endY u v := by
  have hp : endX u v + endY u v =
      2*(1+9*u)^2*(-1+3*v)*(4-9*v) := by unfold endX endY endAxis; ring
  rw [hp]
  exact times (times (times (by norm_num) (power 2 (by omega))) (by omega)) (by omega)

theorem exact_width (y k : ℤ) :
    Good y k ↔ k % 3 = 2 ∧ (y-k-2) % 9 = 0 := by
  constructor
  · intro h
    have hy := get_y h
    obtain ⟨u,hu,hu'⟩ := lift hy
    obtain ⟨v,hv⟩ := get_k h hu
    have hk : k = -1+3*v := by omega
    subst k
    obtain ⟨_,d,i,j,_,hd,hx,hy',_⟩ := h
    obtain ⟨ha,hb,_,he⟩ := last_step y u v hu
    rw [ha,he] at hx
    rw [hb,he] at hy'
    have hh : d*(endX u v+endY u v) = (i+j)*endQ y u v := by
      apply mul_left_cancel₀ (show (729:ℤ) ≠ 0 by norm_num)
      linear_combination hx + hy'
    have hq : ¬3 ∣ endQ y u v := by
      intro hq
      have hp := times hd (unit_pair u v)
      rw [hh] at hp
      exact hp (dvd_mul_of_dvd_right hq _)
    have hf := (unit_q hy).mp hq
    omega
  · rintro ⟨hk,hy⟩
    have hy' : y % 3 = 1 := by omega
    obtain ⟨u,hu,hu'⟩ := lift hy'
    obtain ⟨v,rfl⟩ : ∃ v : ℤ, k = -1+3*v := ⟨(k+1)/3, by omega⟩
    have hq : ¬3 ∣ endQ y u v := (unit_q hy').mpr (by omega)
    obtain ⟨ha,hb,hc,he⟩ := last_step y u v hu
    refine ⟨?_,endQ y u v,endX u v,endY u v,endZ y u v,hq,?_,?_,?_⟩
    · rw [he]
      omega
    · rw [ha,he]
      ring
    · rw [hb,he]
      ring
    · rw [hc,he]
      ring

theorem six (k : ℤ) (hk : ¬3∣k) :
    Good 1 k ∨ Good (-2) k ∨ Good 4 k ∨
    Good 1 (-k) ∨ Good (-2) (-k) ∨ Good 4 (-k) := by
  simp only [exact_width]
  omega

#print axioms exact_width
#print axioms six

end Rotate

end ThreeCubesResearch.QC
