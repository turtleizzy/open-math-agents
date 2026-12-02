import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Integral points on the cubic cone in §2 of H. W. Richmond,
*On rational solutions of x³ + y³ + z³ = R* (1930). -/

namespace ThreeCubesResearch
namespace Ryley

/-- Richmond's variables are u=x+y+z, v=y+z and z. -/
def OnCone (n : ℤ) : Prop :=
  ∃ u v z : ℤ, u^3 = 3*v*(u^2-z^2) ∧ n = (u-v)^3+(v-z)^3+z^3

theorem represents {n : ℤ} (h : OnCone n) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨u,v,z,_,hn⟩ := h
  exact ⟨u-v,v-z,z,hn⟩

private theorem factor {u v z n : ℤ} (cone : u^3 = 3*v*(u^2-z^2))
    (total : n=(u-v)^3+(v-z)^3+z^3) : n=3*v^2*(u-z) := by
  linear_combination total + cone

/-- Normalize z/u to lowest terms. The square of its cubed denominator divides 3n. -/
private theorem slope {u v z n : ℤ} (hu : u ≠ 0) (cone : u^3=3*v*(u^2-z^2))
    (total : n=3*v^2*(u-z)) :
    ∃ a b g : ℤ, u=b*g ∧ z=a*g ∧ b^6 ∣ 3*n := by
  have hg : 0 < Int.gcd z u := by
    by_contra! hh
    have h := Int.gcd_dvd_right z u
    rw [show Int.gcd z u=0 by omega] at h
    exact hu (by simpa using h)
  obtain ⟨g,a,b,hpos,hab,hz,hub⟩ := Int.exists_gcd_one' hg
  have hg0 : (g : ℤ)^2 ≠ 0 := by positivity
  have hprod : (g : ℤ)^2*((g : ℤ)*b^3)=(g : ℤ)^2*(3*v*(b^2-a^2)) := by
    rw [hz,hub] at cone
    linear_combination cone
  have he := mul_left_cancel₀ hg0 hprod
  have hc : IsCoprime b a := (Int.isCoprime_iff_gcd_eq_one.2 hab).symm
  have hc' : IsCoprime b (b^2-a^2) := by
    have hh := (hc.pow_right (n:=2)).neg_right.add_mul_left_right b
    rw [show b^2-a^2 = -(a^2)+b*b by ring]
    exact hh
  have hd : b^3 ∣ 3*v := hc'.pow_left.dvd_of_dvd_mul_right (he ▸ dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hd
  refine ⟨a,b,g,hub,hz,k^2*(u-z),?_⟩
  calc
    3*n = (3*v)^2*(u-z) := by rw [total]; ring
    _ = _ := by rw [hk]; ring

private theorem small_divisor {c q : ℤ} (hc : ¬3 ∣ c)
    (hf : ∀ p : ℕ, p.Prime → ¬(p : ℤ)^3 ∣ c)
    (h : q^6 ∣ 81*c ∨ q^3 ∣ 3*c) : q=1 ∨ q= -1 := by
  by_contra! hu
  have hnu : q.natAbs ≠ 1 := by omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hnu
  have hpq : (p : ℤ) ∣ q := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
  by_cases h3 : p=3
  · subst p
    apply hc
    rcases h with h | h
    · have he := (pow_dvd_pow_of_dvd hpq 6).trans h
      norm_num at he
      omega
    · have he := (pow_dvd_pow_of_dvd hpq 3).trans h
      norm_num at he
      omega
  · have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    have hco : IsCoprime (p : ℤ) 3 := by
      apply pp.coprime_iff_not_dvd.2
      intro hh
      have hn : p ∣ 3 := by exact_mod_cast hh
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hn)
    apply hf p hp
    rcases h with h | h
    · have he := (pow_dvd_pow (p : ℤ) (by decide : 3 ≤ 6)).trans ((pow_dvd_pow_of_dvd hpq 6).trans h)
      have h81 : IsCoprime ((p : ℤ)^3) 81 := by
        simpa using (hco.pow_left.pow_right : IsCoprime ((p : ℤ)^3) ((3 : ℤ)^4))
      exact h81.dvd_of_dvd_mul_left he
    · exact hco.pow_left.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd hpq 3).trans h)

/-- Integral specialization of the cone with unrestricted integer parameter s. -/
theorem specialization (s : ℤ) : OnCone (27*(s*(2-3*s)^2)) := by
  let a := 3*s-1
  let u := 3*(1-a^2)
  exact ⟨u,1,a*u,by dsimp [u]; ring,by dsimp [u,a]; ring⟩

theorem neg {n : ℤ} (h : OnCone n) : OnCone (-n) := by
  obtain ⟨u,v,z,cone,total⟩ := h
  exact ⟨-u,-v,-z,by linear_combination -cone,by linear_combination -total⟩

private theorem shape {c a : ℤ} (hc : ¬3 ∣ c) (he : 3*c=(1-a)^2*(1+a)) :
    ∃ s : ℤ, c=s*(2-3*s)^2 := by
  have h3 : (3 : ℤ) ∣ (1-a)^2*(1+a) := ⟨c,he.symm⟩
  have P : Prime (3 : ℤ) := by norm_num
  have ha : 3 ∣ 1+a := by
    rcases P.dvd_or_dvd h3 with hh | hh
    · obtain ⟨b,hb⟩ := P.dvd_of_dvd_pow hh
      exfalso
      apply hc
      refine ⟨b^2*(1+a),?_⟩
      rw [hb] at he
      linarith only [he.trans (show (3*b)^2*(1+a)=3*(3*(b^2*(1+a))) by ring)]
    · exact hh
  obtain ⟨s,hs⟩ := ha
  refine ⟨s,?_⟩
  rw [show a=3*s-1 by omega] at he
  linarith only [he.trans (show (1-(3*s-1))^2*(1+(3*s-1)) = 3*(s*(2-3*s)^2) by ring)]

/-- On positive or negative cube-free cores prime to 3, the classical cone
covers exactly the displayed family and its negative. -/
theorem core_iff {c : ℤ} (hc : ¬3 ∣ c)
    (hf : ∀ p : ℕ, p.Prime → ¬(p : ℤ)^3 ∣ c) :
    OnCone (27*c) ↔ ∃ s : ℤ, c=s*(2-3*s)^2 ∨ c= -(s*(2-3*s)^2) := by
  constructor
  · rintro ⟨u,v,z,cone,total⟩
    have hN := factor cone total
    have hu : u ≠ 0 := by
      rintro rfl
      have he : v*z^2=0 := by linarith only [cone]
      rcases mul_eq_zero.mp he with h | h
      · rw [h] at hN
        exact hc (by simp at hN; simp [hN])
      · have hz : z=0 := (sq_eq_zero_iff).mp h
        rw [hz] at hN
        exact hc (by simp at hN; simp [hN])
    obtain ⟨a,b,g,hub,hz,hb6⟩ := slope hu cone hN
    have hB := small_divisor hc hf (q:=b) (.inl (by convert hb6 using 1; ring))
    obtain ⟨A,hA⟩ : ∃ A : ℤ, z=A*u := by
      rcases hB with h | h
      · exact ⟨a,by rw [hz,hub,h]; ring⟩
      · exact ⟨-a,by rw [hz,hub,h]; ring⟩
    have he : u^2*u = u^2*(3*v*(1-A^2)) := by rw [hA] at cone; linear_combination cone
    have hu' := mul_left_cancel₀ (pow_ne_zero 2 hu) he
    have hcv : 3*c=v^3*((1-A)^2*(1+A)) := by
      rw [hA,hu'] at hN
      linarith only [hN.trans (show 3*v^2*(3*v*(1-A^2)-A*(3*v*(1-A^2)))=
        9*(v^3*((1-A)^2*(1+A))) by ring)]
    have hV := small_divisor hc hf (q:=v) (.inr ⟨_,hcv⟩)
    rcases hV with hv | hv
    · rw [hv] at hcv
      obtain ⟨s,hs⟩ := shape hc (by simpa using hcv)
      exact ⟨s,.inl hs⟩
    · have hneg : ¬3 ∣ -c := by omega
      rw [hv] at hcv
      obtain ⟨s,hs⟩ := shape (a:=A) hneg (by linear_combination -hcv)
      exact ⟨s,.inr (by omega)⟩
  · rintro ⟨s,h | h⟩
    · rw [h]
      exact specialization s
    · rw [h,mul_neg]
      exact neg (specialization s)

/-- Among square-free cores prime to 3, the only ones reached by the cone are ±1. -/
theorem squarefree_core {c : ℤ} (hc : ¬3 ∣ c) (hsf : Squarefree c) :
    OnCone (27*c) ↔ c=1 ∨ c= -1 := by
  have hfree (p : ℕ) (hp : p.Prime) (hd : (p : ℤ)^3 ∣ c) : False := by
    have hu := hsf (p : ℤ) (show (p : ℤ)*(p : ℤ) ∣ c by
      rw [← sq]; exact (pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hd)
    have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    exact pp.not_isUnit hu
  rw [core_iff hc hfree]
  constructor
  · rintro ⟨s,hs⟩
    have hd : (2-3*s)*(2-3*s) ∣ c := by
      rcases hs with hh | hh
      · exact ⟨s,by rw [hh]; ring⟩
      · exact ⟨-s,by rw [hh]; ring⟩
    have hu := Int.isUnit_iff_natAbs_eq.mp (hsf _ hd)
    have he : s=1 := by omega
    subst s
    norm_num at hs
    exact hs
  · rintro (rfl | rfl) <;> exact ⟨1,by norm_num⟩

end Ryley
end ThreeCubesResearch
