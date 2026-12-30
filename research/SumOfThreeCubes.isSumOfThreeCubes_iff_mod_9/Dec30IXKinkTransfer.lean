import Dec30IXAxisDescent

/-! A critical cross transfers every power of its detected prime factor. -/
namespace ThreeCubesResearch.IX.Kink

open ThreeCubesResearch.IX.Axis

section
variable {R : Type*} [CommRing R] [IsDomain R] {d e f a b c i j k q : R}

/-- The test on all simultaneous quotients remains valid after one division. -/
theorem test_quotient {x y z : R}
    (test : Test q d e f a b c i j k) (hn : q ≠ 0)
    (hx : i = q*x) (hy : j = q*y) (hz : k = q*z) :
    Test q d e f a b c x y z := by
  intro l u v w hl hu hv hw hr hp
  exact test (q*l) u v w (mul_ne_zero hn hl) (by rw [hx,hu,mul_assoc])
    (by rw [hy,hv,mul_assoc]) (by rw [hz,hw,mul_assoc]) hr hp

theorem power_transfer (n : ℕ) (h : Rel d e f a b c i j k) (hp : Prime q)
    (hcop : ¬ q ∣ d ∨ ¬ q ∣ a) (test : Test q d e f a b c i j k) (hk : q^n ∣ k) :
    q^n ∣ i ∧ q^n ∣ j := by
  induction n generalizing i j k with
  | zero => simp
  | succ n ih =>
    have hk' := (dvd_pow_self q (Nat.succ_ne_zero n)).trans hk
    have hj := test 1 i j k one_ne_zero (one_mul i).symm (one_mul j).symm
      (one_mul k).symm h hk'
    obtain ⟨x,hx⟩ := h.prime hp hcop hj hk'
    obtain ⟨y,hy⟩ := hj
    obtain ⟨z,hz⟩ := hk'
    have hh := h
    rw [hx,hy,hz] at hh
    rw [pow_succ',hz,mul_dvd_mul_iff_left hp.ne_zero] at hk
    obtain ⟨hli,hlj⟩ := ih (hh.cancel hp.ne_zero)
      (test_quotient test hp.ne_zero hx hy hz) hk
    rw [hx,hy,pow_succ']
    exact ⟨mul_dvd_mul_left _ hli,mul_dvd_mul_left _ hlj⟩

theorem strip_linear (n : ℕ) (hp : Prime q) (h : q ^ n ∣ a*b) (ha : ¬ q ∣ a) :
    q ^ n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have hb := (hp.dvd_or_dvd ((dvd_pow_self q (Nat.succ_ne_zero n)).trans h)).resolve_left ha
    obtain ⟨u,hu⟩ := hb
    rw [hu,mul_left_comm,pow_succ',mul_dvd_mul_iff_left hp.ne_zero] at h
    rw [hu,pow_succ']
    exact mul_dvd_mul_left _ (ih h)
end

open Polynomial

theorem no_rational_root {K : Type*} [Field K] {q T : K[X]} {a : K} {n : ℕ}
    (hp : Prime q) (hd : 1 < q.natDegree) (hn : T ≠ 0)
    (hu : T.natDegree ≤ n*q.natDegree) (ha : T.IsRoot a) (h : q^n ∣ T) : False := by
  obtain ⟨S,hS⟩ := dvd_iff_isRoot.mpr ha
  have hl : X - C a ≠ 0 := (irreducible_X_sub_C a).ne_zero
  have hsn : S ≠ 0 := fun h0 => hn (by rw [hS,h0,mul_zero])
  have hnd : ¬ q ∣ X-C a := by
    intro hq
    have := natDegree_le_of_dvd hq hl
    rw [natDegree_X_sub_C] at this
    omega
  rw [hS] at h
  have hlow := natDegree_le_of_dvd (strip_linear n hp h hnd) hsn
  rw [natDegree_pow] at hlow
  rw [hS,natDegree_mul hl hsn,natDegree_X_sub_C] at hu
  omega

#print axioms test_quotient
#print axioms power_transfer
#print axioms strip_linear
#print axioms no_rational_root

end ThreeCubesResearch.IX.Kink
