import Dec28PoleDerivative
import Dec28PoleSlopes
import Dec28PoleShort

/-! One more range of pole orders using the derivative and the next break. -/
namespace ThreeCubesResearch.Pole

theorem nonzero_pole_fifteen {s M r e V p d l : ℤ}
    (hn : ¬(3:ℤ) ∣ e) (hM : 3 ∣ M) (hs : 0 < s) (sn : ¬(9:ℤ) ∣ s)
    (hp : 0 < p) (lim : 3*p ≤ l) (width : s*l ≤ 30)
    (mult : ¬(3:ℤ) ∣ s → 3 ∣ l)
    (eq : (s*(e-3*V)-3*M*r)*p = 3*s*d*l)
    (extra : 3*p < l → l ≤ 4*l-10*p-1) : False := by
  obtain ⟨a,b⟩ := resonance hn hM sn eq
  have strict : 3*p < l := by
    by_contra! no
    rw [show l = 3*p by omega] at eq
    have he : (s*(e-3*V)-3*M*r)*1 = 3*s*(3*d)*1 := by
      apply mul_right_cancel₀ hp.ne'
      linear_combination eq
    have c := (resonance hn hM sn he).1
    omega
  have h := order_defect (extra strict)
  by_cases three : 3 ∣ s
  · have h₁ := mul_le_mul_of_nonneg_right (show 3 ≤ s by omega) (show 0 ≤ l by omega)
    omega
  have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) (show 0 ≤ l by omega)
  have h₂ := b (mult three)
  omega

theorem flat_fifteen {M p e V W : ℤ} (m : 3 ∣ M) (top : M ≤ 15)
    (hp : 0 < p) (small : 3*p ≤ M) (ne : ¬(3:ℤ) ∣ e)
    (eq : (e-3*V)*p=3*M*(W-V)) : False := by
  have z := (resonance (V:=V) (s:=1) (r:=0) (d:=W-V) (p:=p) (l:=M) ne m (by decide)
    (by linear_combination eq)).2 m
  omega

theorem next_drop {a b p j a' b' δ : ℚ} (hp : 0 < p) (hδ : 0 < δ)
    (line : a' = a + j*δ) (bound : b' ≤ b + (j-p)*δ) : b'-a' < b-a := by
  nlinarith [mul_pos hp hδ]

end ThreeCubesResearch.Pole
