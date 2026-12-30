import Mathlib.Tactic

/-! CRT phase, differencing and powers in the reciprocal average. -/
namespace ThreeCubesResearch.ICN.Reciprocal

theorem common_congruence {r d c u m : ℤ} (hd : d ∣ u) (h : IsCoprime r d) :
    r*d ∣ m-(u^3-c*r^3) ↔ r ∣ m-u^3 ∧ d ∣ m+c*r^3 := by
  have hr' : r ∣ c*r^3 := ⟨c*r^2,by ring⟩
  have hd' : d ∣ u^3 := dvd_pow hd (by decide)
  constructor
  · intro hm
    have h₁ := (dvd_mul_right r d).trans hm
    have h₂ := (dvd_mul_left d r).trans hm
    rw [show m-u^3 = (m-(u^3-c*r^3))-c*r^3 by ring,
      show m+c*r^3 = (m-(u^3-c*r^3))+u^3 by ring]
    exact ⟨dvd_sub h₁ hr',dvd_add h₂ hd'⟩
  · rintro ⟨hr,hd''⟩
    apply h.mul_dvd
    · rw [show m-(u^3-c*r^3)=m-u^3+c*r^3 by ring]
      exact dvd_add hr hr'
    · rw [show m-(u^3-c*r^3)=m+c*r^3-u^3 by ring]
      exact dvd_sub hd'' hd'

theorem crt_phase (B v c g l t z q m b h : ℤ) (hg : g ≠ 0)
    (hb : B-v^3 = g*b) (h₁ : m=B+g*q*h)
    (h₂ : m=v^3-c*(g*l)^3+g*l*t*z) :
    l*t*z = b+c*g^2*l^3+q*h := by
  apply mul_left_cancel₀ hg
  linear_combination h₁-h₂+hb

theorem crt_inverse (c g l t z q b h T L : ℤ)
    (he : l*t*z = b+c*g^2*l^3+q*h) (ht : q ∣ t*T-1) (hl : q ∣ l*L-1) :
    q ∣ z-T*(c*g^2*l^2+b*L) := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨j,hc⟩ := hl
  refine ⟨T*L*h-a*z-j*t*T*z+j*T*c*g^2*l^2,?_⟩
  linear_combination T*L*he - z*ha + (T*c*g^2*l^2-t*T*z)*hc

theorem shift_difference {K : Type*} [Field K] (a b x h : K)
    (hx : x ≠ 0) (hy : x+h ≠ 0) :
    a*(x+h)^2+b/(x+h)-(a*x^2+b/x) =
    a*(2*h*x+h^2) - b*h/(x*(x+h)) := by
  field_simp
  ring

theorem shift_poles {K : Type*} [Field K] (b h : K) (p : K → K)
    (hb : b ≠ 0) (hh : h ≠ 0) :
    let f := fun x => x*(x+h)*p x - b*h
    f 0 ≠ 0 ∧ f (-h) ≠ 0 := by
  dsimp only
  simp [hb,hh]

theorem phase_exponents (δ ρ : ℚ) (hd : 69/100 < δ) (h : δ < ρ)
    (hr : ρ < 71/100) (hc : 13*δ+4*ρ<12) :
    let Q := δ+ρ
    let H := 2+ρ
    let J := 2*Q-H
    let E := J+Q/6-ρ/2
    1/6 < δ-Q/3 ∧ Q/3 < ρ-1/6 ∧ ρ < 2*Q/3 ∧ J < 1/6 ∧
    E = (13*δ+4*ρ-12)/6 ∧ E < 0 ∧ 7*ρ/2 < H ∧ 3*ρ+1/2 < H := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem height_exponents :
    let s : ℚ := 12/17
    13*s+4*s=12 ∧ (2+s)/3=46/51 ∧ (5-2*s)/3=61/51 ∧ (17-6*s)/3=217/51 := by
  norm_num

#print axioms common_congruence
#print axioms crt_phase
#print axioms crt_inverse
#print axioms shift_difference
#print axioms shift_poles
#print axioms phase_exponents
#print axioms height_exponents
end ThreeCubesResearch.ICN.Reciprocal
