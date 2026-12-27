import Dec27TransferNorm
import Dec26Image63Norm

/-! Primitivity, conjugation and separation of prime support. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def Primitive (C : Eis) : Prop := IsCoprime C (star C)

variable {P Q p : ℕ} {b d n : ℤ} {A B : Eis}

theorem Good.weaken (h : Good b P d) (hl : Q≤P) : Good b Q d := by
  refine ⟨h.pos,?_⟩
  intro p hp pd
  obtain ⟨gt,e⟩ := h.prime p hp pd
  exact ⟨hl.trans_lt gt,e⟩

theorem Good.separate (h : Good b P d) (ne : n≠0) (hl : n.natAbs≤P) :
    IsCoprime n d := by
  apply CRSplit.coprime_of_prime
  intro p hp pn
  exact h.free p hp ((Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natCast_dvd.mp pn)).trans hl)

theorem Primitive.one : Primitive 1 := ⟨1,0,by simp⟩

theorem Primitive.conj (h : Primitive A) : Primitive (star A) := by
  unfold Primitive
  rw [star_star]
  exact IsCoprime.symm h

theorem Primitive.pow (h : Primitive A) (k : ℕ) : Primitive (A^k) := by
  unfold Primitive
  rw [star_pow]
  exact IsCoprime.pow h

theorem cross (hc : IsCoprime A.norm B.norm) : IsCoprime A (star B) := by
  have e := hc.map (algebraMap ℤ Eis)
  rw [algebraMap_norm_eq_mul_star,algebraMap_norm_eq_mul_star] at e
  exact (e.of_isCoprime_of_dvd_left (dvd_mul_right _ _)).of_isCoprime_of_dvd_right
    (dvd_mul_left _ _)

theorem Primitive.mul (ha : Primitive A) (hb : Primitive B)
    (hc : IsCoprime A.norm B.norm) : Primitive (A*B) := by
  unfold Primitive at *
  rw [star_mul]
  exact ((cross hc).mul_right ha).mul_left (hb.mul_right (cross hc.symm))

theorem Primitive.coords (h : Primitive A) : IsCoprime A.re A.im := by
  obtain ⟨U,V,e⟩ := h
  have a := congrArg QuadraticAlgebra.re e
  simp only [re_add,re_mul,re_star,im_star,re_one] at a
  exact ⟨U.re+V.re,-U.im-V.re+V.im,by linear_combination a⟩

theorem primitive_of_coords (h : IsCoprime A.re A.im) (ht : ¬3∣A.norm) : Primitive A := by
  rw [norm_formula] at ht
  exact EisensteinCube.conjugates_coprime h (Int.prime_three.coprime_iff_not_dvd.mpr ht)

theorem primitive_prime (hp : p.Prime) (sp : p%3=1) (hn : A.norm=(p:ℤ)) : Primitive A := by
  apply primitive_of_coords
  · apply CRSplit.coprime_of_prime
    intro q hq hr hi
    have h2 : (q:ℤ)^2∣A.norm := by
      rw [norm_formula]
      exact dvd_add (dvd_sub (pow_dvd_pow_of_dvd hr _) (by rw [sq];exact mul_dvd_mul hr hi))
        (pow_dvd_pow_of_dvd hi _)
    rw [hn] at h2
    have h3 : q^2∣p := by exact_mod_cast h2
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((dvd_pow_self q (by decide : (2:ℕ)≠0)).trans h3)
    have le := Nat.le_of_dvd hp.pos h3
    subst q
    nlinarith [hp.two_le]
  · rw [hn]
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by omega)

#print axioms Primitive.coords
#print axioms primitive_prime

end ThreeCubesResearch.ResidualTransfer
