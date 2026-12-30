import Dec30QCCoxRead

/-! A pair sum and pair norm force both individual divisibilities. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid

variable {X Y Z b d n α : ℤ}

theorem separate (hg : IsCoprime 6 b) (hs : b^2 ∣ Y+Z) (hq : b^4 ∣ Y^2-Y*Z+Z^2) :
    b^2 ∣ Y ∧ b^2 ∣ Z := by
  have cp : IsCoprime (2*3) b := hg
  have h₃ : IsCoprime ((b^2)^2) 3 := cp.of_mul_left_right.symm.pow_left.pow_left
  have h₂ : IsCoprime (b^2) 2 := cp.of_mul_left_left.symm.pow_left
  have s : b^2 ∣ Y-Z := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply h₃.dvd_of_dvd_mul_left
    rw [show 3*(Y-Z)^2=4*(Y^2-Y*Z+Z^2)-(Y+Z)^2 by ring]
    apply dvd_sub _ (pow_dvd_pow_of_dvd hs 2)
    rw [←pow_mul]
    exact dvd_mul_of_dvd_right hq _
  constructor
  · apply h₂.dvd_of_dvd_mul_left
    rw [show 2*Y=(Y+Z)+(Y-Z) by ring]
    exact dvd_add hs s
  · apply h₂.dvd_of_dvd_mul_left
    rw [show 2*Z=(Y+Z)-(Y-Z) by ring]
    exact dvd_sub hs s

theorem scaled_away (hn : ¬∃ i : ℤ, i^3=n) (hd : d ≠ 0)
    (e : X^3+Y^3+Z^3=n*d^3) : Y+Z ≠ 0 := by
  intro h
  have u : X^3=n*d^3 := by rw [show Z= -Y by omega] at e; linear_combination e
  obtain ⟨v,hv⟩ := (Int.pow_dvd_pow_iff (a:=d) (b:=X) (by decide : 3 ≠ 0)).mp
    ⟨n,by rw [u,_root_.mul_comm]⟩
  apply hn
  refine ⟨v,mul_right_cancel₀ (pow_ne_zero 3 hd) ?_⟩
  rw [←mul_pow,_root_.mul_comm v d,←hv,u]

theorem separate_norm (hn : ¬∃ i : ℤ, i^3=n) (hd : d ≠ 0) (hg : IsCoprime 6 b)
    (e : X^3+Y^3+Z^3=n*d^3) (hs : b^2 ∣ Y+Z)
    (u : N n (lineVec X d)=(Y+Z)*α) (hα : b^4 ∣ α) : b^2 ∣ Y ∧ b^2 ∣ Z :=
  separate hg hs (by rw [first_norm u e (scaled_away hn hd e)];exact hα)

#print axioms separate
#print axioms scaled_away
#print axioms separate_norm

end Cox

end ThreeCubesResearch.QC
