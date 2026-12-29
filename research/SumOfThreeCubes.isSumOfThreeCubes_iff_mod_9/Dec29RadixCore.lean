import Dec28XSArithmetic

/-! Coherent integer sequences in an arbitrary base and their limits at the primes dividing that base. -/
namespace ThreeCubesResearch.Radix

open Filter

structure Digits (b : ℕ) where
  val : ℕ → ℤ
  step : ℕ → ℤ
  bound : ℤ
  short : ∀ j, |step j| ≤ bound
  next : ∀ j, val (j+1) = val j + (b:ℤ)^j*step j

variable {b p : ℕ} [Fact p.Prime] (x y z : Digits b) (hp : p ∣ b)

omit [Fact p.Prime] in
theorem Digits.dvd (d : Digits b) (hp : p ∣ b) (j : ℕ) : (↑p:ℤ)^j ∣ d.val (j+1)-d.val j := by
  rw [d.next, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp) _) _

noncomputable def Digits.lim (d : Digits b) (hp : p ∣ b) : ℤ_[p] :=
  PadicInt.ofIntSeq d.val (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub d.val p (d.dvd hp))

theorem Digits.read (d : Digits b) (hp : p ∣ b) {r j : ℕ} (hr : r ≤ j) :
    PadicInt.toZModPow r (d.lim hp) = d.val j := by
  rw [← PadicInt.cast_toZModPow r j hr]
  unfold Digits.lim
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub d.val p (d.dvd hp), ZMod.cast_intCast (pow_dvd_pow p hr)]

def Accurate (n : ℤ) : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ j ≥ M, (b:ℤ)^(j+r) ∣ x.val j^3+y.val j^3+z.val j^3-n

include hp in
theorem value {n : ℤ} (acc : Accurate x y z n) :
    (x.lim hp)^3+(y.lim hp)^3+(z.lim hp)^3=n := by
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨M,hM⟩ := acc 0
  let j := max r M
  have hj : r ≤ j := le_max_left _ _
  have hd : (p:ℤ)^r ∣ x.val j^3+y.val j^3+z.val j^3-n :=
    (pow_dvd_pow _ hj).trans ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp) _).trans
      (by simpa using hM j (le_max_right _ _)))
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^r)).mpr (by simpa using hd)
  simp only [map_add,map_pow,map_intCast,x.read hp hj,y.read hp hj,z.read hp hj]
  push_cast at eq
  exact sub_eq_zero.mp eq

/-- Cancellation of the common factor in one Taylor step. -/
theorem tangent_dvd (bn : b ≠ 0) (a e c U V W n : ℤ) {r j : ℕ} (hr : r≤j)
    (h : (b:ℤ)^(j+r) ∣ U^3+V^3+W^3-n)
    (k : (b:ℤ)^(j+1+r) ∣
      (U+(b:ℤ)^j*a)^3+(V+(b:ℤ)^j*e)^3+(W+(b:ℤ)^j*c)^3-n) :
    (b:ℤ)^r ∣ 3*(a*U^2+e*V^2+c*W^2) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  have main : 3*(a*U^2+e*V^2+c*W^2) =
      (b:ℤ)^r*(b*t-s) - (b:ℤ)^j*(3*(a^2*U+e^2*V+c^2*W)+(b:ℤ)^j*(a^3+e^3+c^3)) := by
    apply mul_left_cancel₀ (pow_ne_zero j (by exact_mod_cast bn : (b:ℤ)≠0))
    rw [pow_add] at hs
    rw [pow_add,pow_succ (b:ℤ)] at ht
    linear_combination ht - hs
  rw [main]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _)


#print axioms Digits.read
#print axioms value
#print axioms tangent_dvd

end ThreeCubesResearch.Radix
