import PairSumFibers

/-! A dyadic unit of square norm in the cubic field with uniformizer
w³ = 2. The absence of a linear term forces a square modulo w⁴.
This gives a quadratic order of discriminant dividing w². -/

namespace ThreeCubesResearch.StrictThree

private theorem norm_table : ∀ a b c u v : ZMod 4, u*v=1 →
    a^3 + 2*(2*b)^3 + 4*c^3 - 6*a*(2*b)*c = u^2 → a = 1 := by
  decide

theorem dyadic_digits {a b c u : ℤ_[2]} (hb : 2∣b) (hu : IsUnit u)
    (h : a^3 + 2*b^3 + 4*c^3 - 6*a*b*c = u^2) :
    4 ∣ a-1 ∧ 2 ∣ c-c^2 := by
  constructor
  · obtain ⟨t,ht⟩ := hb
    obtain ⟨v,hv⟩ := isUnit_iff_dvd_one.mp hu
    let f : ℤ_[2] →+* ZMod 4 := PadicInt.toZModPow 2
    rw [ht] at h
    have h₁ := congrArg f h
    have h₂ := congrArg f hv.symm
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h₁ h₂
    have ha := norm_table _ _ _ _ _ h₂ h₁
    have hk : a-1 ∈ RingHom.ker f := by rw [RingHom.mem_ker,map_sub,ha,map_one,sub_self]
    change a-1 ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 2) at hk
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
    norm_num at hk
    exact hk
  · let g := PadicInt.toZModPow (p:=2) 1
    have hh : ∀ i : ZMod (2^1), i-i^2=0 := by decide
    have hk : c-c^2 ∈ RingHom.ker g := by rw [RingHom.mem_ker,map_sub,map_pow,hh]
    change c-c^2 ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 1) at hk
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
    norm_num at hk
    exact hk

variable {R : Type*} [CommRing R]

theorem norm_product (a b c w : R) (h : w^3=2) :
    (a+b*w+c*w^2)*((a^2-2*b*c)+(2*c^2-a*b)*w+(b^2-a*c)*w^2) =
      a^3+2*b^3+4*c^3-6*a*b*c := by
  linear_combination (b^3 + 2*c^3 - 2*a*b*c + (b^2*c-a*c^2)*w) * h

/-- Explicit approximation to a square in the cubic order. -/
theorem square_lift {a b c w : R} (hw : w^3=2)
    (ha : 4 ∣ a-1) (hb : 2 ∣ b) (hc : 2 ∣ c-c^2) :
    w^4 ∣ (a+b*w+c*w^2)-(1+c*w)^2 := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  obtain ⟨r,hr⟩ := hc
  use s*w^2+t-c+r*w
  linear_combination hs + w*ht + w^2*hr -
    (s*(w^3+2)+(t-c)*w+r*w^2)*hw

/-- Trace and discriminant after dividing the generator by w². -/
theorem small_discriminant {a b t w : R} (hw : w^3=2)
    (h : a-b^2 = w^4*t) : (w*b)^2-4*(-t) = w^2*a := by
  linear_combination -(w^2)*h - (w^3+2)*t*hw

theorem rank_test {s d : ℕ} (lower : s ≤ d) (upper : d ≤ s+1)
    (odd : d%2=1) : d = s + (if s%2=0 then 1 else 0) := by
  split <;> omega

end ThreeCubesResearch.StrictThree
