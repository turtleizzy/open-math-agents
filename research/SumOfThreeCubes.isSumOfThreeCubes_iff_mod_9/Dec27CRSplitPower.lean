import Dec27CRSplitDirection

/-! Exact orders on either chosen side of the Eisenstein norm. -/

namespace ThreeCubesResearch.CRSplit

def ExactPower (p k : ℕ) (x : ℤ) : Prop :=
  (p:ℤ)^k ∣ x ∧ ¬(p:ℤ)^(k+1) ∣ x

variable {p k : ℕ} {m K B C D t z a j u x y : ℤ}

theorem ExactPower.congr (hy : ExactPower p k y) (e : x ≡ y [ZMOD (p:ℤ)^(k+1)]) :
    ExactPower p k x :=
  ⟨(e.of_dvd (pow_dvd_pow _ (by omega))).dvd_iff.mpr hy.1,mt e.dvd_iff.mp hy.2⟩

theorem ExactPower.mul_iff (hy : IsCoprime (p:ℤ) y) :
    ExactPower p k (x*y) ↔ ExactPower p k x := by
  constructor
  · intro h
    exact ⟨hy.pow_left.dvd_of_dvd_mul_right h.1,
      fun d => h.2 (dvd_mul_of_dvd_left d _)⟩
  · intro h
    exact ⟨dvd_mul_of_dvd_left h.1 _,fun d => h.2 (hy.pow_left.dvd_of_dvd_mul_right d)⟩

theorem ExactPower.unit (hp : p.Prime) (hu : ¬(p:ℤ)∣u) (k : ℕ) :
    ExactPower p k ((p:ℤ)^k*u) := by
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ]
  exact fun d => hu ((mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp d)

theorem Chart.side_product (c : Chart m 1 K B C D t z) (hj : (p:ℤ)^k∣j^2+3) :
    side m K B z t j * side m K B z t (-j) ≡
      (m^2*z^3-3)*(4*B) [ZMOD (p:ℤ)^k] := by
  have h := c.identity
  simp only [one_pow,mul_one,one_mul] at h
  have eq : (m^2*z^3-3)*(4*B)-side m K B z t j*side m K B z t (-j) =
      (j^2+3)*(m*t*(z-K))^2 := by
    unfold side
    linear_combination h
  rw [Int.modEq_iff_dvd,eq]
  exact dvd_mul_of_dvd_left hj _

theorem Direction.exact (hp : p.Prime) (hs : p%3=1)
    (c : Chart m 1 K B C D t z) (hu : ¬(p:ℤ)∣u)
    (d : Direction m K B z t p a j ((p:ℤ)^k*u) k) :
    ExactPower p k (m^2*z^3-3) ∧
    ∀ J : ℤ, J ≡ j [ZMOD p] → (p:ℤ)^(k+1) ∣ J^2+3 →
      ExactPower p k (side m K B z t J) ∧ ¬(p:ℤ) ∣ side m K B z t (-J) := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (ExactPower.unit hp hu k).congr d.value
  refine ⟨he,?_⟩
  intro J e hJ
  have ne : ¬(p:ℤ) ∣ side m K B z t (-J) := by
    apply mt _ d.right
    exact (((e.neg.mul_right (m*t*(z-K))).add_left (2*B+3*m^2*K^2*(z-K)))).dvd_iff.mp
  have h4 : (4:ZMod p)≠0 := by
    rw [show (4:ZMod p)=2^2 by ring]
    exact pow_ne_zero _ (prime_two_three hp (split_gt hp hs)).1
  have cop : IsCoprime (p:ℤ) (4*B) := by
    apply cp_cast hp
    push_cast
    exact mul_ne_zero h4 (cast_ne d.denom)
  exact ⟨(ExactPower.mul_iff (cp_cast hp (cast_ne ne))).mp
    (((ExactPower.mul_iff cop).mpr he).congr (c.side_product hJ)),ne⟩

theorem lift_sign (hp : p.Prime) (hs : p%3=1) (hj : (p:ℤ)∣j^2+3) (k : ℕ) :
    ∃ J : ℤ, J ≡ j [ZMOD p] ∧ (p:ℤ)^k ∣ J^2+3 := by
  have ne : ¬(p:ℤ)∣j := by
    intro h
    have h3 := (prime_two_three hp (split_gt hp hs)).2
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hj
    push_cast at e
    simp [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h,h3] at e
  have e : j^2 ≡ -3 [ZMOD p] := Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using hj))
  obtain ⟨J,hJ,he⟩ := lift_square hp hs ne e k
  exact ⟨J,hJ,by simpa using he.symm.dvd⟩

#print axioms Direction.exact
#print axioms lift_sign

end ThreeCubesResearch.CRSplit
