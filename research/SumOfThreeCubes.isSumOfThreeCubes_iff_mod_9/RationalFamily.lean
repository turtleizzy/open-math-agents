import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A denominator obstruction for the rational parametrization in the pinned module. -/

namespace ThreeCubesResearch

/-- The middle coordinate in the displayed rational proof upstream. -/
def middle (r : ℚ) : ℚ := 6*r*(3-r^2)/(r^2+3)^2

private theorem no_common {a b : ℤ} (h : IsCoprime a b) {p : ℕ} (hp : p.Prime)
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
  obtain ⟨s,t,e⟩ := h
  have hd : (p : ℤ) ∣ 1 := e ▸ dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  have hn : p ∣ 1 := by exact_mod_cast hd
  exact hp.ne_one (Nat.dvd_one.mp hn)

private theorem norm_limits (a b : ℤ) (hab : IsCoprime a b) :
    ¬(8 : ℤ) ∣ a^2+3*b^2 ∧ ¬(9 : ℤ) ∣ a^2+3*b^2 := by
  constructor
  · intro h
    have tab : ∀ x y : ZMod 8, x^2+3*y^2=0 → 4*x=0 ∧ 4*y=0 := by decide
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).2 h
    push_cast at e
    obtain ⟨ex,ey⟩ := tab _ _ e
    have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*a) 8).1 (by push_cast; exact ex)
    have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*b) 8).1 (by push_cast; exact ey)
    exact no_common hab Nat.prime_two (by omega) (by omega)
  · intro h
    have tab : ∀ x y : ZMod 9, x^2+3*y^2=0 → 3*x=0 ∧ 3*y=0 := by decide
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).2 h
    push_cast at e
    obtain ⟨ex,ey⟩ := tab _ _ e
    have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*a) 9).1 (by push_cast; exact ex)
    have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*b) 9).1 (by push_cast; exact ey)
    exact no_common hab Nat.prime_three (by omega) (by omega)

private theorem good_factor {D : ℕ} (hD : ¬D ∣ 12) (h8 : ¬8 ∣ D) (h9 : ¬9 ∣ D) :
    ∃ p : ℕ, p.Prime ∧ p ∣ D ∧ p ≠ 2 ∧ p ≠ 3 := by
  by_contra! h
  have hd : D ∣ 12 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd 12 D).2
    intro p k hp hpk
    cases k with
    | zero => simp
    | succ k =>
      have hpd : p ∣ D := (dvd_pow_self _ (by omega : k+1 ≠ 0)).trans hpk
      by_cases h2 : p=2
      · subst p
        have hk : k ≤ 1 := by
          by_contra! hh
          exact h8 ((pow_dvd_pow 2 (by omega : 3 ≤ k+1)).trans hpk)
        interval_cases k <;> decide
      · have := h p hp hpd h2
        subst p
        have hk : k=0 := by
          by_contra hh
          exact h9 ((pow_dvd_pow 3 (by omega : 2 ≤ k+1)).trans hpk)
        subst k
        decide
  exact hD hd

private theorem coprime_factor {a b : ℤ} (hab : IsCoprime a b) {p : ℕ}
    (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (hD : (p : ℤ) ∣ a^2+3*b^2) :
    IsCoprime (p : ℤ) (216*a^2*b^4*(3*b^2-a^2)^3) := by
  let : Fact p.Prime := ⟨hp⟩
  have nz (q : ℕ) (hq : q.Prime) (h : p ≠ q) : (q : ZMod p) ≠ 0 := by
    intro eq
    have := (CharP.cast_eq_zero_iff (ZMod p) p q).1 eq
    exact h ((Nat.prime_dvd_prime_iff_eq hp hq).1 this)
  have h2' : (2 : ZMod p) ≠ 0 := nz 2 Nat.prime_two h2
  have h3' : (3 : ZMod p) ≠ 0 := nz 3 Nat.prime_three h3
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hD
  push_cast at e
  have hb : (b : ZMod p) ≠ 0 := by
    intro eb
    have ea : (a : ZMod p)=0 := by simpa [eb] using e
    exact no_common hab hp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 ea)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 eb)
  have ha : (a : ZMod p) ≠ 0 := by intro ea; simp [ea,h3',hb] at e
  have he : (3*(b : ZMod p)^2-(a : ZMod p)^2) ≠ 0 := by
    intro ez
    have hf : (2 : ZMod p)*3*(b : ZMod p)^2=0 := by linear_combination ez+e
    exact mul_ne_zero (mul_ne_zero h2' h3') (pow_ne_zero _ hb) hf
  apply (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.2
  intro hd
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  push_cast at hh
  rw [show (216 : ZMod p) = (2*3)^3 by norm_num] at hh
  simp [h2',h3',ha,hb,he] at hh

private theorem cleared_relation (a b n Y : ℤ) (t : ℚ) (hb : 0 < b)
    (hn : (n : ℚ) = t^3*((a : ℚ)/b))
    (hy : (Y : ℚ) = t*middle ((a : ℚ)/b)) :
    Y^3*(a^2+3*b^2)^6 = n*(216*a^2*b^4*(3*b^2-a^2)^3) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : (a : ℚ)^2+3*(b : ℚ)^2 ≠ 0 := by positivity
  have hm : (Y : ℚ)*((a : ℚ)^2+3*(b : ℚ)^2)^2 =
      t*(6*a*b*(3*(b : ℚ)^2-(a : ℚ)^2)) := by
    rw [hy, middle]
    field_simp
  have hn' : (n : ℚ)*b=t^3*a := (by rw [hn]; field_simp)
  have he := congrArg (· ^ 3) hm
  have eq : (Y : ℚ)^3*((a : ℚ)^2+3*(b : ℚ)^2)^6 =
      (n : ℚ)*(216*(a : ℚ)^2*(b : ℚ)^4*(3*(b : ℚ)^2-(a : ℚ)^2)^3) := by
    linear_combination he - (216*(a : ℚ)^2*(b : ℚ)^3*(3*(b : ℚ)^2-(a : ℚ)^2)^3)*hn'
  exact_mod_cast eq

/-- A rational common scale can give an integral middle coordinate at an integral
target only if some prime sixth power divides that target. -/
theorem scaled_middle_sixth_power (n Y : ℤ) (r t : ℚ) (hr : r ≠ 0)
    (hn : (n : ℚ) = t^3*r) (hy : (Y : ℚ) = t*middle r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ)^6 ∣ n := by
  let a := r.num
  let b : ℤ := r.den
  have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
  have hfrac : (a : ℚ)/b = r := by simpa [a,b] using r.num_div_den
  have ha : a ≠ 0 := by intro e; rw [e] at hfrac; simp [hr.symm] at hfrac
  have hab : IsCoprime a b := r.isCoprime_num_den
  have he := cleared_relation a b n Y t hb (by simpa [hfrac] using hn) (by simpa [hfrac] using hy)
  let D := a^2+3*b^2
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hc : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hd
  by_cases hs : D.toNat ∣ 12
  · have hleN := Nat.le_of_dvd (by decide : 0 < 12) hs
    have hle : a^2+3*b^2 ≤ 12 := by change D ≤ 12; omega
    have hD12 : D ∣ 12 := by
      rw [← hc]
      exact_mod_cast hs
    have hasq : 0 < a^2 := sq_pos_of_ne_zero ha
    have hb1 : b=1 := by nlinarith [sq_nonneg (b-2)]
    rw [hb1] at he hle
    change a^2+3*b^2 ∣ 12 at hD12
    rw [hb1] at hD12
    have hmin : -3 ≤ a := by nlinarith [sq_nonneg (a+4)]
    have hmax : a ≤ 3 := by nlinarith [sq_nonneg (a-4)]
    refine ⟨2,Nat.prime_two,?_⟩
    interval_cases a <;> norm_num at hD12 <;> norm_num at ha <;> norm_num at he ⊢ <;> omega
  · obtain ⟨h8,h9⟩ := norm_limits a b hab
    obtain ⟨p,hp,hpd,h2,h3⟩ := good_factor hs (by omega) (by omega)
    have hd' : (p : ℤ) ∣ D := by rw [← hc]; exact_mod_cast hpd
    have hco := coprime_factor hab hp h2 h3 hd'
    have hpow : (p : ℤ)^6 ∣ n*(216*a^2*b^4*(3*b^2-a^2)^3) :=
      he ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd' 6) _
    exact ⟨p,hp,hco.pow_left.dvd_of_dvd_mul_right hpow⟩

end ThreeCubesResearch
