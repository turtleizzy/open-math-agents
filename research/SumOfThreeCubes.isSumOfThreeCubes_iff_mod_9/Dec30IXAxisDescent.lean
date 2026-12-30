import Mathlib

/-! A double quadratic factor transfers across the critical changes of degree three. -/
namespace ThreeCubesResearch.IX.Axis

section Identities
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Both rows of the three graph pairs annihilate a vector. -/
def Rel (d e f a b c i j k : R) : Prop :=
  d*i - e*j + f*k = 0 ∧ a*i - b*j + c*k = 0

variable {d e f a b c i j k q B : R}

theorem from_cross (hB : B ≠ 0)
    (hi : b*f-c*e = B*i) (hj : a*f-c*d = B*j) (hk : a*e-b*d = B*k) :
    Rel d e f a b c i j k := by
  constructor
  · apply mul_left_cancel₀ hB
    linear_combination -d*hi + e*hj - f*hk
  · apply mul_left_cancel₀ hB
    linear_combination -a*hi + b*hj - c*hk

theorem Rel.cancel (h : Rel d e f a b c (q*i) (q*j) (q*k)) (hn : q ≠ 0) :
    Rel d e f a b c i j k := by
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination h.1
  · apply mul_left_cancel₀ hn
    linear_combination h.2

omit [IsDomain R] in
theorem Rel.prime (h : Rel d e f a b c i j k) (hp : Prime q)
    (hcop : ¬ q ∣ d ∨ ¬ q ∣ a) (hj : q ∣ j) (hk : q ∣ k) : q ∣ i := by
  rcases hcop with hd|ha
  · have hq : q ∣ d*i := by
      rw [show d*i = e*j-f*k by linear_combination h.1]
      exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hk _)
    exact (hp.dvd_or_dvd hq).resolve_left hd
  · have hq : q ∣ a*i := by
      rw [show a*i = b*j-c*k by linear_combination h.2]
      exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hk _)
    exact (hp.dvd_or_dvd hq).resolve_left ha

/-- The test is only needed for quotients of the original three crosses.
It is the input obtained by reducing at the backward direction. -/
def Test (q d e f a b c i j k : R) : Prop :=
  ∀ (l x y z : R), l ≠ 0 → i = l*x → j = l*y → k = l*z →
    Rel d e f a b c x y z → q ∣ z → q ∣ y

omit [IsDomain R] in
/-- A leading evaluation at a selected direction supplies the test.
The observation map only needs to be defined consistently on the
divisors that occur. This permits changing the mark before reduction. -/
theorem leading_test {S : Type*} [CommRing S] [IsDomain S]
    {ev : R → S} {u v w : S} (hu : u = 0) (hv : v ≠ 0)
    (zero : ∀ z, ∀ l : R, l ≠ 0 → k = l*z → q ∣ z → ev z = 0)
    (detect : ∀ y, ∀ l : R, l ≠ 0 → j = l*y → ev y = 0 → q ∣ y)
    (observe : ∀ (l x y z : R), l ≠ 0 → i = l*x → j = l*y → k = l*z →
      Rel d e f a b c x y z → u*ev x-v*ev y+w*ev z=0) :
    Test q d e f a b c i j k := by
  intro l x y z hl hi hj hk h hq
  have he := observe l x y z hl hi hj hk h
  rw [hu,zero z l hl hk hq,zero_mul,mul_zero,add_zero,zero_sub,neg_eq_zero] at he
  exact detect y l hl hj (mul_eq_zero.mp he |>.resolve_left hv)

theorem double_transfer (h : Rel d e f a b c i j k) (hp : Prime q)
    (hcop : ¬ q ∣ d ∨ ¬ q ∣ a) (test : Test q d e f a b c i j k) (hk : q^2 ∣ k) :
    q^2 ∣ i ∧ q^2 ∣ j := by
  have hk' : q ∣ k := dvd_trans (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)) hk
  have hj := test 1 i j k one_ne_zero (one_mul i).symm (one_mul j).symm
    (one_mul k).symm h hk'
  have hi := h.prime hp hcop hj hk'
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  obtain ⟨z,hz⟩ := hk
  rw [pow_two,mul_assoc] at hz
  have hh := h
  rw [hx,hy,hz] at hh
  have hh' := hh.cancel hp.ne_zero
  have hk'' : q ∣ q*z := dvd_mul_right _ _
  have hy' := test q x y (q*z) hp.ne_zero hx hy hz hh' hk''
  have hx' := hh'.prime hp hcop hy' hk''
  rw [hx,hy,pow_two]
  exact ⟨mul_dvd_mul_left _ hx',mul_dvd_mul_left _ hy'⟩

end Identities

open Polynomial

/-- A rational shared value forbids a nonzero quartic multiple of a
quadratic square. Choose an affine chart containing the rational root. -/
theorem no_quartic {K : Type*} [Field K] {q T : K[X]} {a : K}
    (hp : Prime q) (hd : q.natDegree = 2) (hn : T ≠ 0)
    (hu : T.natDegree ≤ 4) (ha : T.IsRoot a) (h : q^2 ∣ T) : False := by
  obtain ⟨S,hS⟩ := dvd_iff_isRoot.mpr ha
  have hl : X - C a ≠ 0 := (irreducible_X_sub_C a).ne_zero
  have hsn : S ≠ 0 := fun h0 => hn (by rw [hS,h0,mul_zero])
  have hnd : ¬ q ∣ X-C a := by
    intro hq
    have := natDegree_le_of_dvd hq hl
    rw [hd,natDegree_X_sub_C] at this
    omega
  rw [hS] at h
  have hs : q ∣ S := (hp.dvd_or_dvd ((dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans h)).resolve_left hnd
  obtain ⟨U,hU⟩ := hs
  have hh : q ∣ (X-C a)*U := by
    rw [hU,mul_left_comm,pow_two] at h
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
  have hU' := (hp.dvd_or_dvd hh).resolve_left hnd
  have hqS : q^2 ∣ S := by
    rw [hU,pow_two]
    exact mul_dvd_mul_left _ hU'
  have hlow := natDegree_le_of_dvd hqS hsn
  rw [natDegree_pow,hd] at hlow
  rw [hS,natDegree_mul hl hsn,natDegree_X_sub_C] at hu
  omega

#print axioms from_cross
#print axioms Rel.cancel
#print axioms Rel.prime
#print axioms leading_test
#print axioms double_transfer
#print axioms no_quartic

end ThreeCubesResearch.IX.Axis
