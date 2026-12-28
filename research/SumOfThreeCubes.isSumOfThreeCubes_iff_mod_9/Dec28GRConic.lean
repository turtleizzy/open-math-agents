import Mathlib

/-!
An arithmetic obstruction to changing 3-integrality along a common quadratic cover.
The two integral entries of the logarithmic derivative are kept projective.
-/

namespace ThreeCubesResearch.GRConic

variable {m e s d z C D E p q r L l : ℤ}

private theorem pr : Prime (3:ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)

private theorem unit_mul {a b : ℤ} (ha : ¬3∣a) (hb : ¬3∣b) : ¬3∣a*b :=
  fun h => (pr.dvd_or_dvd h).elim ha hb

private theorem unit_pow {a : ℤ} (ha : ¬3∣a) (n : ℕ) : ¬3∣a^n :=
  fun h => ha (pr.dvd_of_dvd_pow h)

private theorem no_root {e z C D E : ℤ} (he : e≠0) (hc : ¬3∣C) (hd : ¬3∣D)
    (h : 3*e^3*C=z^2*(D*z+3*E*e)) : False := by
  have hz : 3∣z := by
    by_contra h₁
    have hh : 3∣z^2*(D*z+3*E*e) := by rw [←h]; exact ⟨e^3*C,by ring⟩
    have h₂ := (pr.dvd_or_dvd hh).resolve_left (unit_pow h₁ 2)
    have h₃ := unit_mul hd h₁
    rw [show 3*E*e=3*(E*e) by ring] at h₂
    omega
  obtain ⟨t,rfl⟩ := hz
  have h₀ : 3∣e^3*C := by
    refine ⟨3*t^2*(D*t+E*e),?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination h
  obtain ⟨u,rfl⟩ := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd h₀).resolve_right hc)
  exact no_root (e:=u) (z:=t) (E:=E) (by omega) hc hd (by
    apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
    linear_combination h)
termination_by e.natAbs
decreasing_by omega

private theorem cast9 {a : ℤ} : 3∣a ↔ 3*(a:ZMod 9)=0 := by
  rw [show (3:ZMod 9)=((3:ℤ):ZMod 9) by decide,←Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

private theorem primitive (he : 3∣e) (h₀ : ¬(3∣s ∧ 3∣d ∧ 3∣z))
    (h : s^3+3*s*d^2+4*z^3=12*m*e^3) : ¬3∣d := by
  intro hd
  have test : ∀ a b : ZMod 9, a^3+4*b^3=0 → 3*a=0 ∧ 3*b=0 := by decide +kernel
  obtain ⟨t,rfl⟩ := he
  obtain ⟨u,rfl⟩ := hd
  have hn : (9:ℤ)∣s^3+4*z^3 := ⟨36*m*t^3-3*s*u^2,by linear_combination h⟩
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hn
  push_cast at hv
  obtain ⟨hs,hz⟩ := test _ _ hv
  exact h₀ ⟨cast9.mpr hs,dvd_mul_right 3 u,cast9.mpr hz⟩

private theorem ordinary (hm : ¬3∣m)
    (h : s^3+3*s*d^2+4*z^3=12*m) : 3∣s*d^2 := by
  have test : ∀ a b c : ZMod 9, 3*(a^3+3*a*b^2+4*c^3)=0 →
      a^3+3*a*b^2+4*c^3≠0 → 3*(a*b^2)=0 := by decide +kernel
  have h₃ := cast9.mp (show 3∣s^3+3*s*d^2+4*z^3 by rw [h];omega)
  have h₉ := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    (show ¬ (9:ℤ)∣s^3+3*s*d^2+4*z^3 by rw [h];omega)
  apply cast9.mpr
  push_cast at h₃ h₉ ⊢
  exact test _ _ _ h₃ h₉

/-- Numerator of the projective logarithmic derivative in a chart. -/
def top (m e s d z p q r : ℤ) :=
  2*p*s*d^2+4*((q-3*m*p)*e^3+3*r*z^2*e)

/-- Denominator of the same derivative. -/
def bot (s d q : ℤ) := q*s*d^2

theorem integral (hm : ¬3∣m) (hq : ¬3∣q)
    (h : s^3+3*s*d^2+4*z^3=12*m) :
    ¬3∣top m 1 s d z p q r ∧ 3∣bot s d q := by
  obtain ⟨t,ht⟩ := ordinary hm h
  rw [show top m 1 s d z p q r=4*q+3*(2*p*t+4*(r*z^2-m*p)) by
        unfold top;linear_combination 2*p*ht,
      show bot s d q=3*(q*t) by unfold bot;linear_combination q*ht]
  omega

private theorem eliminate (hm : ¬3∣m) (he : e≠0)
    (h : s^3+3*s*d^2+4*z^3=12*m*e^3)
    {J : ℤ} (hj : ¬3∣J) (hd : ¬3∣d)
    (f : J*s*d^2=12*l*(C*e^3+3*r*z^2*e)) : False := by
  let P := J*d^2
  let H := 4*l*(C*e^2+3*r*z^2)
  have hp : ¬3∣P := unit_mul hj (unit_pow hd 2)
  have hs : P*s=3*e*H := by unfold P H;linear_combination f
  have hf : J*(s^3+4*z^3)=12*e^3*(J*m-3*l*C)-108*l*r*z^2*e := by
    linear_combination J*h-3*f
  have fc : 3*e^3*(4*P^3*(J*m-3*l*C)-9*J*H^3)=
      z^2*(4*J*P^3*z+3*(36*l*r*P^3)*e) := by
    have hs₃ := congrArg (fun a : ℤ => a^3) hs
    linear_combination J*hs₃-P^3*hf
  have hu : ¬3∣4*P^3*(J*m-3*l*C) := by
    apply unit_mul (unit_mul (by decide) (unit_pow hp 3))
    have h₁ := unit_mul hj hm
    rw [show 3*l*C=3*(l*C) by ring];omega
  refine no_root he ?_ (unit_mul (unit_mul (by decide) hj) (unit_pow hp 3)) fc
  rw [show 9*J*H^3=9*(J*H^3) by ring]
  omega

theorem pole (hm : ¬3∣m) (he : e≠0) (he₃ : 3∣e)
    (h₀ : ¬(3∣s ∧ 3∣d ∧ 3∣z))
    (h : s^3+3*s*d^2+4*z^3=12*m*e^3)
    (hq : ¬3∣q) (hL : ¬3∣L) (hl : 3∣l) :
    L*bot s d q ≠ l*top m e s d z p q r := by
  intro f
  have hd := primitive he₃ h₀ h
  obtain ⟨k,rfl⟩ := hl
  have hj : ¬3∣L*q-2*p*(3*k) := by
    have hu := unit_mul hL hq
    rw [show 2*p*(3*k)=3*(2*p*k) by ring]
    omega
  apply eliminate (l:=k) (C:=q-3*m*p) (r:=r) hm he h hj hd
  unfold top bot at f
  linear_combination f

#print axioms integral
#print axioms pole

end ThreeCubesResearch.GRConic
