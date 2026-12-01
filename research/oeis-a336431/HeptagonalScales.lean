import Practical
import Mathlib

namespace A336431
open Finset

def bases : Finset ℕ := {1440,1620,1800,1920,2160,2400,2700}
def sigma (m : ℕ) := ∑ d ∈ m.divisors, d

lemma sigma_scale {m p : ℕ} (hm : 0 < m) (hp : 0 < p) : p*sigma m ≤ sigma (m*p) := by
  let u := m.divisors.image (fun d => p*d)
  have hsub : u ⊆ (m*p).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨by simpa [Nat.mul_comm m p] using Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hm hp).ne'⟩
  have hf : ∑ x ∈ u, x = p*sigma m := by
    rw [sum_image,sigma,mul_sum]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  rw [← hf]
  exact sum_le_sum_of_subset_of_nonneg hsub (by simp)

lemma properties {m : ℕ} (hm : m∈bases) :
    0 < m ∧ 3 ∣ m ∧ m/3 ∣ 30^7 ∧ Nat.IsPractical m := by
  simp only [bases, mem_insert, mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨by decide,by decide,by decide,?_⟩
  · exact A373687.practical_family (a:=5) (b:=2) (t:=5) (by decide) (by decide) (by decide +kernel)
  · exact A373687.practical_family (a:=2) (b:=4) (t:=5) (by decide) (by decide) (by decide +kernel)
  · exact A373687.practical_family (a:=3) (b:=2) (t:=25) (by decide) (by decide) (by decide +kernel)
  · exact A373687.practical_family (a:=7) (b:=1) (t:=5) (by decide) (by decide) (by decide +kernel)
  · exact A373687.practical_family (a:=4) (b:=3) (t:=5) (by decide) (by decide) (by decide +kernel)
  · exact A373687.practical_family (a:=5) (b:=1) (t:=25) (by decide) (by decide) (by decide +kernel)
  · exact A373687.practical_family (a:=2) (b:=3) (t:=25) (by decide) (by decide) (by decide +kernel)

lemma practical_doubling {m : ℕ} (hm : 0 < m) (hp : Nat.IsPractical m) (j : ℕ) :
    Nat.IsPractical (m*2^j) := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    apply A373687.practical_mul ih (by decide)
    have := Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr (by positivity : m*2^j ≠ 0))
    omega

lemma base_scale {n : ℕ} (hn : 5186160<n) : ∃ m j : ℕ, m∈bases ∧
    5*(m*2^j)^2+3*(m*2^j)<2*n ∧ n ≤ m*(2^j)^2*sigma m := by
  let P := fun j : ℕ => 2*n ≤ 5*(1440*2^j)^2+3*(1440*2^j)
  have hex : ∃ j, P j := by
    refine ⟨2*n,?_⟩
    have h := Nat.lt_two_pow_self (n:=2*n)
    dsimp [P]
    nlinarith
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    have hh := Nat.find_spec hex
    rw [show Nat.find hex=0 by omega] at hh
    dsimp [P] at hh
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hnext := Nat.find_spec hex
  have hprev := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj] at hnext
  simp only [P,pow_succ] at hnext
  dsimp [P] at hprev
  have ht : 1 ≤ 2^j := Nat.one_le_two_pow
  have ht2 : 2^j ≤ (2^j)^2 := by nlinarith
  have hs0 : sigma 1440 = 4914 := by decide +kernel
  by_cases h0 : n ≤ 1440*(2^j)^2*4914
  · exact ⟨1440,j,by decide,by omega,by simpa [hs0] using h0⟩
  have hs1 : sigma 1620 = 5082 := by decide +kernel
  by_cases h1 : n ≤ 1620*(2^j)^2*5082
  · exact ⟨1620,j,by decide,by nlinarith only [h0,ht2],by simpa [hs1] using h1⟩
  have hs2 : sigma 1800 = 6045 := by decide +kernel
  by_cases h2 : n ≤ 1800*(2^j)^2*6045
  · exact ⟨1800,j,by decide,by nlinarith only [h1,ht2],by simpa [hs2] using h2⟩
  have hs3 : sigma 1920 = 6120 := by decide +kernel
  by_cases h3 : n ≤ 1920*(2^j)^2*6120
  · exact ⟨1920,j,by decide,by nlinarith only [h2,ht2],by simpa [hs3] using h3⟩
  have hs4 : sigma 2160 = 7440 := by decide +kernel
  by_cases h4 : n ≤ 2160*(2^j)^2*7440
  · exact ⟨2160,j,by decide,by nlinarith only [h3,ht2],by simpa [hs4] using h4⟩
  have hs5 : sigma 2400 = 7812 := by decide +kernel
  by_cases h5 : n ≤ 2400*(2^j)^2*7812
  · exact ⟨2400,j,by decide,by nlinarith only [h4,ht2],by simpa [hs5] using h5⟩
  have hs6 : sigma 2700 = 8680 := by decide +kernel
  exact ⟨2700,j,by decide,by nlinarith only [h5,ht2],by rw [hs6]; nlinarith only [hnext,ht2]⟩

lemma adequate_scale {n : ℕ} (hn : 5186160<n) : ∃ T : ℕ, 0<T ∧
    (∃ u : ℕ,T ∣ 30^u) ∧ Nat.IsPractical (3*T) ∧ 5*(3*T)^2+3*(3*T)<2*n ∧
      n ≤ (3*T)*sigma (3*T) := by
  obtain ⟨m,j,hm,hlo,hhi⟩ := base_scale hn
  obtain ⟨hm0,h3,hdiv,hpm⟩ := properties hm
  have heq := Nat.mul_div_cancel' h3
  let T := (m/3)*2^j
  have he : 3*T=m*2^j := by dsimp [T]; rw [← mul_assoc,heq]
  have hpj : 0 < 2^j := by positivity
  have hT : 0<T := by have := Nat.mul_pos hm0 hpj; omega
  refine ⟨T,hT,⟨7+j,?_⟩,he ▸ practical_doubling hm0 hpm j,by rwa [he],?_⟩
  · rw [pow_add]
    exact Nat.mul_dvd_mul hdiv (pow_dvd_pow_of_dvd (by decide : 2 ∣ 30) j)
  · rw [he]
    have hh := Nat.mul_le_mul_left (m*2^j) (sigma_scale hm0 hpj)
    nlinarith only [hh,hhi]
end A336431
