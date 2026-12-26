import PairSumFibers

/-! The nontrivial unramified norm-one squareclass at three gives
an anisotropic conic. The arithmetic here is over the actual 3-adic field. -/

namespace ThreeCubesResearch.StrictThree

private theorem test_mod_nine : ∀ x y z : ZMod (3^2),
    x^2 + y^2 = 3*z^2 → x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 := by
  decide

private theorem no_unit {x y z : ℤ_[3]} (h : x^2 + y^2 = 3*z^2) :
    x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 := by
  have e := congrArg (PadicInt.toZModPow (p:=3) 2) h
  simp only [map_add, map_pow, map_mul, map_ofNat] at e
  obtain ⟨a,b,c⟩ := test_mod_nine _ _ _ e
  exact ⟨fun h => a (h ▸ map_one _), fun h => b (h ▸ map_one _),
    fun h => c (h ▸ map_one _)⟩

/-- The class of 3 is not a norm from the unramified quadratic extension. -/
theorem anisotropic {a b c : ℚ_[3]} (h : a^2 + b^2 = 3*c^2) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  let s : Finset ℚ_[3] := {a,b,c}
  obtain ⟨m,hm,hmax⟩ := s.exists_max_image (fun x => ‖x‖) ⟨a, by simp [s]⟩
  have ha : ‖a‖ ≤ ‖m‖ := hmax a (by simp [s])
  have hb : ‖b‖ ≤ ‖m‖ := hmax b (by simp [s])
  have hc : ‖c‖ ≤ ‖m‖ := hmax c (by simp [s])
  by_cases hm0 : m = 0
  · simp [hm0] at ha hb hc
    exact ⟨ha,hb,hc⟩
  let x : ℤ_[3] := ⟨a/m, by rw [norm_div]; exact div_le_one_of_le₀ ha (norm_nonneg _)⟩
  let y : ℤ_[3] := ⟨b/m, by rw [norm_div]; exact div_le_one_of_le₀ hb (norm_nonneg _)⟩
  let z : ℤ_[3] := ⟨c/m, by rw [norm_div]; exact div_le_one_of_le₀ hc (norm_nonneg _)⟩
  have e : x^2 + y^2 = (↑(3:ℕ) : ℤ_[3])*z^2 := by
    apply PadicInt.ext
    rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast,
        PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_pow]
    change (a/m)^2 + (b/m)^2 = (↑(3:ℕ) : ℚ_[3])*(c/m)^2
    rw [div_pow,div_pow,div_pow,← add_div,h,mul_div_assoc]
    norm_num
  norm_num at e
  obtain ⟨hx,hy,hz⟩ := no_unit e
  simp only [s,Finset.mem_insert, Finset.mem_singleton] at hm
  exfalso
  rcases hm with hma|hmb|hmc
  · apply hx
    apply PadicInt.ext
    rw [PadicInt.coe_one]
    exact (congrArg (· / m) hma.symm).trans (div_self hm0)
  · apply hy
    apply PadicInt.ext
    rw [PadicInt.coe_one]
    exact (congrArg (· / m) hmb.symm).trans (div_self hm0)
  · apply hz
    apply PadicInt.ext
    rw [PadicInt.coe_one]
    exact (congrArg (· / m) hmc.symm).trans (div_self hm0)

/-- In the split and quadratic factors of the cubic algebra,
(t², −(u + vω)²) is in the span of (1,1),(1,ω²) only at zero. -/
theorem no_unramified {t u v A B : ℚ_[3]}
    (ht : t^2 = A + B) (ha : v^2-u^2 = A-B) (hb : v^2-2*u*v = -B) :
    t = 0 ∧ u = 0 ∧ v = 0 := by
  have eq : t^2+(u-2*v)^2 = 3*v^2 := by linear_combination ht - ha + 2*hb
  obtain ⟨h₁,h₂,h₃⟩ := anisotropic eq
  rw [h₃, mul_zero,sub_zero] at h₂
  exact ⟨h₁,h₂,h₃⟩

end ThreeCubesResearch.StrictThree
