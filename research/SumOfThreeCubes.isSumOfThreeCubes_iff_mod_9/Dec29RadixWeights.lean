import Dec29RadixMark

/-! An integral weighted sum of two rational squares detects both denominators at one prime. -/
namespace ThreeCubesResearch.Radix

variable {p : ℕ} {c d h : ℤ} {x y : ℚ}

structure Weights (p : ℕ) (c d : ℤ) : Prop where
  unit : ¬ (p:ℤ) ∣ c
  once : (p:ℤ) ∣ d
  twice : ¬ (p:ℤ)^2 ∣ d

theorem Weights.reduce (w : Weights p c d) (hp : p.Prime) {A B D : ℤ} (hd : (p:ℤ) ∣ D)
    (e : c*A^2+d*B^2=h*D^2) : (p:ℤ) ∣ A ∧ (p:ℤ) ∣ B := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hA : (p:ℤ) ∣ A := by
    apply pr.dvd_of_dvd_pow (n:=2)
    apply (pr.dvd_or_dvd (a:=c) (b:=A^2) ?_).resolve_left w.unit
    rw [eq_sub_of_add_eq e]
    exact dvd_sub (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide))) _)
      (dvd_mul_of_dvd_left w.once _)
  have dv : (p:ℤ)^2 ∣ d*B^2 := by
    rw [show d*B^2=h*D^2-c*A^2 by linear_combination e]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd _) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA _) _)
  obtain ⟨k,hk⟩ := w.once
  rw [hk,mul_assoc,pow_two] at dv
  have div := (mul_dvd_mul_iff_left pr.ne_zero).mp dv
  have nk : ¬ (p:ℤ) ∣ k := by
    intro hh
    apply w.twice
    rw [pow_two,hk]
    exact mul_dvd_mul_left _ hh
  exact ⟨hA, pr.dvd_of_dvd_pow ((pr.dvd_or_dvd div).resolve_left nk)⟩

theorem den_dvd {D : ℕ} {A : ℤ} (e : x*D=A) : x.den ∣ D := by
  have g : (x.den:ℤ) ∣ (D:ℤ)*x.num := by
    refine ⟨A,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←x.mul_den_eq_num,←e]
    ring
  have r := XS.den_cancel x (a:=(D:ℤ)) 1 1 (by simpa using g)
  rw [pow_one] at r
  exact Int.natCast_dvd_natCast.mp r

theorem Weights.no_den (w : Weights p c d) (hp : p.Prime)
    (e : c*x^2+d*y^2=(h:ℚ)) :
    ¬p ∣ x.den ∧ ¬p ∣ y.den := by
  have aux (D : ℕ) (hd : 0 < D) (A B : ℤ) (ha : x*D=A) (hb : y*D=B) :
      ¬p ∣ x.den ∧ ¬p ∣ y.den := by
    induction D using Nat.strong_induction_on generalizing A B with
    | h D ih =>
      by_cases hv : p ∣ D
      · have q : c*A^2+d*B^2=h*(D:ℤ)^2 := by
          apply Int.cast_injective (α:=ℚ)
          push_cast
          rw [←ha,←hb]
          linear_combination (D:ℚ)^2 * e
        obtain ⟨da,db⟩ := w.reduce hp (Int.natCast_dvd_natCast.mpr hv) q
        obtain ⟨A',rfl⟩ := da
        obtain ⟨B',rfl⟩ := db
        obtain ⟨k,rfl⟩ := hv
        have hk : 0<k := Nat.pos_of_ne_zero (by intro z; simp [z] at hd)
        have lt : k<p*k := by nlinarith [hp.one_lt]
        have np : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        push_cast at ha hb
        refine ih k lt hk A' B' ?_ ?_
        · apply mul_left_cancel₀ np
          linear_combination ha
        · apply mul_left_cancel₀ np
          linear_combination hb
      · exact ⟨fun g => hv (g.trans (den_dvd ha)),fun g => hv (g.trans (den_dvd hb))⟩
  exact aux (x.den*y.den) (mul_pos x.den_pos y.den_pos) (x.num*y.den) (y.num*x.den)
    (by push_cast; rw [←x.mul_den_eq_num]; ring) (by push_cast; rw [←y.mul_den_eq_num]; ring)

#print axioms Weights.reduce
#print axioms den_dvd
#print axioms Weights.no_den

end ThreeCubesResearch.Radix
