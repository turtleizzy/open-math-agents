import CubicPath

/-! The analogous tangent and secant restrictions at two for the residue
class 2 modulo 4. Both polar coefficients can be even; their parities
agree, and the one defining the tangent plane cannot be divisible by four. -/

namespace ThreeCubesResearch.SecantsAtTwo

open CubicPath

private def reduceTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem polar_table : ∀ a b c x y z : ZMod 4, a^3+b^3+c^3=0 →
    (reduceTwo a≠0 ∨ reduceTwo b≠0 ∨ reduceTwo c≠0) →
    x^3+y^3+z^3=2 → a^2*x+b^2*y+c^2*z≠0 := by decide +kernel

private theorem even_cube : ∀ d : ZMod 4, reduceTwo d=0 → d^3=0 := by decide
private theorem even_twice : ∀ d : ZMod 4, reduceTwo d=0 → 2*d=0 := by decide
private theorem odd_cube : ∀ d : ZMod 4, reduceTwo d≠0 → 2*d^3=2 := by decide

private theorem mod_four {n : ℤ} {P : Point ℤ} (hp : On n P) :
    (P 0 : ZMod 4)^3+(P 1 : ZMod 4)^3+(P 2 : ZMod 4)^3=(n:ZMod 4)*(P 3:ZMod 4)^3 := by
  simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul] using
    congrArg (fun t : ℤ => (t:ZMod 4)) hp

private theorem zero_two (u : ℤ) : reduceTwo (u:ZMod 4)=0 ↔ (2:ℤ) ∣ u := by
  rw [map_intCast]; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem four_not_dvd_polar {n : ℤ} {P Q : Point ℤ} (hn : n ≡ 2 [ZMOD 4])
    (hP : On n P) (hQ : On n Q) (hp : 2 ∣ P 3)
    (hprim : ¬2 ∣ P 0 ∨ ¬2 ∣ P 1 ∨ ¬2 ∣ P 2) (hq : ¬2 ∣ Q 3) :
    ¬4 ∣ mix n P Q := by
  have hn' : (n:ZMod 4)=2 := (ZMod.intCast_eq_intCast_iff _ _ 4).2 hn
  have eP := mod_four hP
  rw [even_cube _ ((zero_two _).2 hp),mul_zero] at eP
  have eQ := mod_four hQ
  rw [hn',odd_cube _ (fun h => hq ((zero_two _).1 h))] at eQ
  have hh := polar_table _ _ _ _ _ _ eP (by
    rcases hprim with h|h|h
    · exact .inl (fun e => h ((zero_two _).1 e))
    · exact .inr (.inl (fun e => h ((zero_two _).1 e)))
    · exact .inr (.inr (fun e => h ((zero_two _).1 e)))) eQ
  have h2 := even_twice _ ((zero_two _).2 hp)
  intro h
  have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
  unfold mix at bad; push_cast at bad; rw [hn'] at bad
  apply hh
  linear_combination bad+(P 3:ZMod 4)*(Q 3:ZMod 4)*h2

private theorem polar_parity (n : ℤ) (P Q : Point ℤ) :
    (2 ∣ mix n P Q) ↔ (2 ∣ mix n Q P) := by
  change ((2:ℕ):ℤ) ∣ mix n P Q ↔ ((2:ℕ):ℤ) ∣ mix n Q P
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have sq (v : ZMod 2) : v^2=v := by decide +revert
  unfold mix; push_cast; simp only [sq]
  constructor <;> intro h <;> linear_combination h

theorem third_on_line {n s t : ℤ} {P Q : Point ℤ} (hn : n ≡ 2 [ZMOD 4])
    (hP : On n P) (hQ : On n Q) (hp : 2 ∣ P 3)
    (hprim : ¬2 ∣ P 0 ∨ ¬2 ∣ P 1 ∨ ¬2 ∣ P 2) (hq : ¬2 ∣ Q 3)
    (hs : s≠0) (ht : t≠0) (hst : IsCoprime s t)
    (hr : On n (fun i => s*P i+t*Q i)) : ¬2 ∣ s*P 3+t*Q 3 := by
  have hid : (3*s*t)*(s*mix n P Q+t*mix n Q P)=0 := by
    unfold On at hP hQ hr
    unfold mix
    linear_combination hr-s^3*hP-t^3*hQ
  have he := (mul_eq_zero.mp hid).resolve_left (by positivity)
  intro h
  have hd : 2 ∣ t*Q 3 := (dvd_add_right (dvd_mul_of_dvd_right hp s)).mp h
  have p2 : Prime (2:ℤ) := by norm_num
  have hdt := (p2.dvd_mul.mp hd).resolve_right hq
  have hns : ¬2 ∣ s := by
    intro hs2; obtain ⟨a,b,hab⟩ := hst
    have hh : (2:ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hs2 _) (dvd_mul_of_dvd_right hdt _)
    norm_num at hh
  have eq : s*mix n P Q= -(t*mix n Q P) := by linarith
  have hA := (p2.dvd_mul.mp (show 2 ∣ s*mix n P Q by
    rw [eq]; exact dvd_neg.mpr (dvd_mul_of_dvd_left hdt _))).resolve_left hns
  have hB := (polar_parity n P Q).1 hA
  have h4 : (4:ℤ) ∣ s*mix n P Q := by
    rw [eq]; exact dvd_neg.mpr (mul_dvd_mul hdt hB)
  have h4s : IsCoprime (4:ℤ) s := (p2.coprime_iff_not_dvd.2 hns).pow_left (m:=2)
  exact four_not_dvd_polar hn hP hQ hp hprim hq (h4s.dvd_of_dvd_mul_left h4)

end ThreeCubesResearch.SecantsAtTwo
