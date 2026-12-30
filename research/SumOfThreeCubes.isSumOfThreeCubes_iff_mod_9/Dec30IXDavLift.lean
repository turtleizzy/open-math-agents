import Dec30IXDavenport

/-! A contraction modulo every power of three for the Davenport displacement. -/
namespace ThreeCubesResearch.IX.Davenport

set_option maxHeartbeats 1000000

def G (m t : ℤ) : ℤ :=
  (8*m-9)*t + (12*m-13)*(5*t^2 + 20*t^3 + 45*t^4 + 54*t^5 + 27*t^6)

def V (r t : ℤ) : ℤ :=
  t + r*(3*(1+3*r)+7) + 3*G (1+3*r) t

theorem reduced (m b r t : ℤ) (hm : m = 1 + 3*r) (hb : b = 1 + 3*t) :
    (12*m - 13)*b^6 + 9*m^2 - 8 = 9*V r t := by
  rw [hm, hb]
  unfold V G
  ring

theorem G_compatible {a b d : ℤ} (m : ℤ) (h : a ≡ b [ZMOD d]) :
    G m a ≡ G m b [ZMOD d] := by
  unfold G
  exact (h.mul_left _).add (((((((h.pow 2).mul_left _).add ((h.pow 3).mul_left _)).add
    ((h.pow 4).mul_left _)).add ((h.pow 5).mul_left _)).add ((h.pow 6).mul_left _)).mul_left _)

theorem V_compatible {a b d : ℤ} (r : ℤ) (h : a ≡ b [ZMOD d]) :
    V r a ≡ V r b [ZMOD d] :=
  (h.add (Int.ModEq.refl _)).add ((G_compatible _ h).mul_left _)

theorem root (r : ℤ) (k : ℕ) : ∃ t : ℤ, (3:ℤ)^k ∣ V r t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a,h⟩ := ih
    let b := a - V r a
    have f : b ≡ a [ZMOD (3:ℤ)^k] := Int.modEq_iff_dvd.mpr (by
      rw [show a-b = V r a by unfold b; ring]
      exact h)
    have d := Int.modEq_iff_dvd.mp (G_compatible (1+3*r) f.symm)
    refine ⟨b, ?_⟩
    have eq : V r b = 3 * (G (1+3*r) b - G (1+3*r) a) := by
      change b + r*(3*(1+3*r)+7) + 3*G (1+3*r) b = _
      have e : b = a - (a + r*(3*(1+3*r)+7) + 3*G (1+3*r) a) := rfl
      linear_combination e
    rw [eq, pow_succ']
    exact mul_dvd_mul_left _ d

theorem arbitrarily_large (r : ℤ) (k : ℕ) (M : ℤ) :
    ∃ b t : ℤ, M < b ∧ b = 1 + 3*t ∧ b % 2 = (1+3*r) % 2 ∧ (3:ℤ)^k ∣ V r t := by
  obtain ⟨a,h⟩ := root r k
  let q := (3:ℤ)^k
  let l := r-a+2*(|r|+|a|+|M|+1)
  let t := a + q*l
  have q1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have q2 : q ≡ 1 [ZMOD 2] := by
    have w : (3:ℤ) ≡ 1 [ZMOD 2] := by decide
    simpa [q] using w.pow k
  have f : t ≡ a [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨-l, by unfold t; ring⟩
  have ft : t ≡ r [ZMOD 2] := by
    have e := (Int.ModEq.refl a).add (q2.mul_right l)
    have g : a + 1*l ≡ r [ZMOD 2] := by
      unfold Int.ModEq l
      omega
    exact e.trans g
  refine ⟨1+3*t,t,?_,rfl,(Int.ModEq.refl 1).add (ft.mul_left 3),?_⟩
  · have ra := neg_le_abs r
    have aa := abs_nonneg a
    have ma := abs_nonneg M
    have al := le_abs_self a
    have ml := le_abs_self M
    have rl := abs_nonneg r
    have la : 0 ≤ l := by unfold l; omega
    have ll := mul_le_mul_of_nonneg_right q1 la
    unfold t
    unfold l at *
    omega
  · have e := V_compatible r f
    unfold Int.ModEq at e
    exact Int.dvd_of_emod_eq_zero (e.trans (Int.emod_eq_zero_of_dvd h))

theorem three_precision {r t j : ℤ} {k : ℕ} (h : (3:ℤ)^k ∣ V r t)
    (e : 12*j = 9*V r t) : (3:ℤ)^(k+1) ∣ j := by
  have q : (3:ℤ)^(k+1) ∣ 4*j := by
    rw [pow_succ', show 4*j = 3*V r t by omega]
    exact mul_dvd_mul_left _ h
  exact (show IsCoprime (3:ℤ) 4 from ⟨-1,1,by norm_num⟩).pow_left.dvd_of_dvd_mul_left q

#print axioms reduced
#print axioms G_compatible
#print axioms V_compatible
#print axioms root
#print axioms arbitrarily_large
#print axioms three_precision

end ThreeCubesResearch.IX.Davenport
