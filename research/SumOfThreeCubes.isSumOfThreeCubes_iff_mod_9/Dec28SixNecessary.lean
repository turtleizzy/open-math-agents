import Dec28SixAxis

/-! All extra restrictions on primitive local solutions of the constructed plane are necessary. -/
namespace ThreeCubesResearch.Sixth

variable {n j : ℤ} {p k : ℕ}

theorem Local.row (h : Local n j) (hp : p.Prime) (dv : (p:ℤ)^k∣252*n) :
    ∃ c m : ℤ, m^3-2*c^3 ≡ n [ZMOD (p:ℤ)^k] ∧ ((p:ℤ)∣n → ¬(p:ℤ)∣c) := by
  obtain ⟨c,d,e,u⟩ := h p hp k
  exact ⟨c,B n j*d-c*A n j^2,(form_axis dv).symm.trans e,u⟩

theorem Local.prime (h : Local n j) (hp : p.Prime) (d : (p:ℤ)∣n) :
    ∃ x : ZMod p, x^3=2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,m,e,v⟩ := h.row (k:=1) hp (by rw [pow_one];exact dvd_mul_of_dvd_right d _)
  rw [pow_one] at e
  have g := (ZMod.intCast_eq_intCast_iff _ _ p).mpr e
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr d] at g
  push_cast at g
  have u := CRSplit.cast_ne (v d)
  refine ⟨(m:ZMod p)/c,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 3 u)]
  exact sub_eq_zero.mp g

private theorem mod4 : ∀ x y : ZMod 4, x^3-2*y^3=0 → 2*y=0 := by decide

private theorem mod9 : ∀ x y : ZMod 9, x^3-2*y^3≠4 ∧ x^3-2*y^3≠5 ∧
    (x^3-2*y^3=0 → 3*y=0) := by decide

theorem Local.good (h : Local n j) : Good n := by
  obtain ⟨c,m,e,v⟩ := h.row (k:=2) Nat.prime_three (dvd_mul_of_dvd_left (by decide) _)
  norm_num at e v
  have g := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr e
  push_cast at g
  have t := mod9 m c
  rw [g] at t
  refine ⟨?_,?_,?_,fun p hp _ d => h.prime hp d⟩
  · rintro (u|u)
    · exact t.1 (by simpa using (ZMod.intCast_eq_intCast_iff n 4 9).mpr u)
    exact t.2.1 (by simpa using (ZMod.intCast_eq_intCast_iff n 5 9).mpr u)
  · obtain ⟨a,b,f,w⟩ := h.row (k:=2) Nat.prime_two (dvd_mul_of_dvd_left (by decide) _)
    norm_num at f w
    intro hn
    have y := (ZMod.intCast_eq_intCast_iff _ _ 4).mpr f
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd n 4).mpr hn] at y
    push_cast at y
    have u : (4:ℤ)∣2*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      (by simpa using mod4 _ _ y)
    omega
  intro hn
  have u : (9:ℤ)∣3*c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    (by simpa using t.2.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n 9).mpr hn))
  omega

#print axioms Local.good

end ThreeCubesResearch.Sixth
