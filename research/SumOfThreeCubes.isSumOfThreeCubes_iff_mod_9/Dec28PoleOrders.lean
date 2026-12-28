import Dec28PoleCross
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination

/-! Divisibility exclusions for a variation of Laurent solutions near the zero target. -/
namespace ThreeCubesResearch.Pole

private theorem cancel3 {a b : ℤ} (hn : ¬(3:ℤ) ∣ a) (h : (3:ℤ) ∣ a*b) :
    (3:ℤ) ∣ b := by
  have prime : Prime (3:ℤ) := Int.prime_three
  exact (prime.dvd_or_dvd h).resolve_left hn

private theorem cancel9 {a b : ℤ} (hn : ¬(3:ℤ) ∣ a) (h : (9:ℤ) ∣ a*b) :
    (9:ℤ) ∣ b := by
  obtain ⟨k,hk⟩ := cancel3 (b:=b) hn (by omega)
  obtain ⟨w,hw⟩ := h
  have e : a*k = 3*w := by
    rw [hk] at hw
    have H : 3*(a*k) = 3*(3*w) := by linear_combination hw
    omega
  have c := cancel3 (b:=k) hn (by rw [e]; simp)
  omega

theorem flat {M p e V W : ℤ} (m : 3 ∣ M) (top : M ≤ 12)
    (hp : 0 < p) (small : 3*p ≤ M) (ne : ¬(3:ℤ) ∣ e)
    (eq : (e-3*V)*p=3*M*(W-V)) : False := by
  have z : 9 ∣ (e-3*V)*p := by
    obtain ⟨k,hk⟩ := m
    rw [eq, hk]
    exact ⟨k*(W-V),by ring⟩
  have h := cancel9 (a:=e-3*V) (b:=p) (by omega) z
  omega

theorem resonance {s M r e V p d l : ℤ}
    (hn : ¬(3:ℤ) ∣ e) (hM : 3 ∣ M) (hs : ¬(9:ℤ) ∣ s)
    (eq : (s*(e-3*V)-3*M*r)*p = 3*s*d*l) :
    3 ∣ p ∧ (3 ∣ l → 9 ∣ p) := by
  by_cases three : 3 ∣ s
  · obtain ⟨k,hk⟩ := three
    have he : (k*(e-3*V)-M*r)*p = 3*k*d*l := by
      rw [hk] at eq
      have H : 3*((k*(e-3*V)-M*r)*p) = 3*(3*k*d*l) := by linear_combination eq
      omega
    have zn : ¬(3:ℤ) ∣ k*(e-3*V) - M*r := by
      intro h
      have hw := dvd_mul_of_dvd_left hM r
      have hh : 3 ∣ k*(e-3*V) := by omega
      have hq := cancel3 (a:=k) (b:=e-3*V) (by omega) hh
      omega
    constructor
    · apply cancel3 zn
      rw [he]
      exact ⟨k*d*l,by ring⟩
    · rintro ⟨b,hb⟩
      apply cancel9 zn
      rw [he,hb]
      exact ⟨k*d*b,by ring⟩
  · have zn : ¬(3:ℤ) ∣ s*(e-3*V)-3*M*r := by
      intro h
      have hx : 3 ∣ 3*M*r := ⟨M*r,by ring⟩
      have hh : 3 ∣ s*(e-3*V) := by omega
      have hq := cancel3 three hh
      omega
    constructor
    · apply cancel3 zn
      rw [eq]
      exact ⟨s*d*l,by ring⟩
    · rintro ⟨b,hb⟩
      apply cancel9 zn
      rw [eq,hb]
      exact ⟨s*d*b,by ring⟩

end ThreeCubesResearch.Pole
