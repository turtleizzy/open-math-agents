import Dec30IXResidueLocal

/-! Initial block comparison allowing an overhang of fewer than h degrees. -/
namespace ThreeCubesResearch.IX.Wrap

open Polynomial
open ThreeCubesResearch.IX.Residue

variable {R : Type*} [CommRing R] [Nontrivial R] {p h : ℕ}

theorem extract_tail (hh : 0 < h)
    {a b c : R[X]} (ha : a.natDegree < p+h)
    (hd : (X - 1)^(2*p) ∣ a + (X - 1)^p * b + (X - 1)^(2*p) * c) :
    ∃ w : R[X], a = (X - 1)^p * w ∧ w.natDegree < h ∧ (X - 1)^p ∣ w+b := by
  have he : (X - 1)^(2*p) ∣ a + (X - 1)^p * b := by
    simpa using dvd_sub hd (dvd_mul_right ((X - 1)^(2*p)) c)
  have hz : (X - 1)^p ∣ a := by
    have h' := (pow_dvd_pow (X - (1 : R[X])) (show p ≤ 2*p by omega)).trans he
    simpa using dvd_sub h' (dvd_mul_right ((X - 1)^p) b)
  obtain ⟨w,hw⟩ := hz
  have hm : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  refine ⟨w,hw,?_,?_⟩
  · by_cases hw0 : w=0
    · simp [hw0,hh]
    have h1 : (X - (1 : R[X])).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
    rw [hw, (hm.pow p).natDegree_mul' hw0, hm.natDegree_pow, h1] at ha
    omega
  rw [hw, ← mul_add, two_mul, pow_add] at he
  obtain ⟨q,hq⟩ := he
  rw [mul_assoc] at hq
  exact ⟨q, (isRegular_iff_mem_nonZeroDivisors.mpr (hm.pow p).mem_nonZeroDivisors).1 hq⟩

theorem short_X_block {a : R[X]} (ha : a.natDegree < h)
    (hd : X^h ∣ a) : a = 0 := by
  obtain ⟨b,rfl⟩ := hd
  by_cases hb : b = 0
  · simp [hb]
  rw [(monic_X.pow h).natDegree_mul' hb, natDegree_X_pow] at ha
  omega

variable [Fact p.Prime] [CharP R p]

theorem first_wrap (hp : 3 < p) (hh : 0 < h) (hh' : h ≤ p)
    {a b f : R[X]} (da : a.natDegree < p+h) (db : b.natDegree < p) (df : f.natDegree < p)
    (ha : X^h ∣ a) (hf : X^h ∣ f)
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f) :
    2*a-f = 0 ∧ 2*b-f = 0 := by
  obtain ⟨w,hw,dw,he⟩ := extract_tail (a:=a+b-f) (b:=2*a-f) (c:=a) hh
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt da (by omega))) (by omega))) (by
        convert hd using 1
        rw [pow_mul' X 2 p, x_pow_frob (p:=p)]
        ring)
  have hh0 : (X-1)^p ∣ w-(2*b-f) := by
    have h1 : (X-1)^p ∣ 2 * ((X-1)^p * w) := dvd_mul_of_dvd_right (dvd_mul_right _ w) _
    convert dvd_sub he h1 using 1
    linear_combination -2*hw
  have hz : w-(2*b-f)=0 := short_block (p:=p) (by
    rw [two_mul]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega)
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
        (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt db db)) df)))) hh0
  have hlow : X^h ∣ 3*w := by
    have h1 : X^h ∣ 2*X^p*w := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow X hh') 2) w
    convert dvd_sub (dvd_add h1 hf) (dvd_mul_of_dvd_right ha 2) using 1
    rw [x_pow_frob (p:=p)]
    linear_combination 2*hw+hz
  have h3 : IsUnit (3 : R[X]) := by
    simpa using (CharP.isUnit_natCast_iff (R:=R[X]) (Fact.out : p.Prime)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp)
  have hw0 : w=0 := short_X_block dw (h3.dvd_mul_left.mp hlow)
  rw [hw0,mul_zero] at hw
  rw [hw0] at hz
  exact ⟨by linear_combination 2*hw+hz, by linear_combination -hz⟩

#print axioms extract_tail
#print axioms short_X_block
#print axioms first_wrap

end ThreeCubesResearch.IX.Wrap

namespace ThreeCubesResearch.IX.Wrap

open Polynomial
open ThreeCubesResearch.IX.Residue

variable {K : Type*} [Field K] {p h : ℕ} [Fact p.Prime] [CharP K p]

theorem cancel_tail (hh : 0 < h) (hh' : h ≤ p)
    {u v f l : K[X]} (du : u.natDegree < p+h) (dv : v.natDegree < p)
    (hu : (X-1)^h ∣ u) (hf : (X-1)^h ∣ f)
    (hd : (X-1)^(2*p) ∣ X^(2*p)*u + v + 2*(X-1)^p*l*f) :
    u = -v := by
  obtain ⟨w,hw,dw,he⟩ := extract_tail (a:=u+v) (b:=2*(u+l*f)) (c:=u) hh
    (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt du (by omega))) (by
      convert hd using 1
      rw [pow_mul' X 2 p, x_pow_frob (p:=p)]
      ring)
  have hw0 : w = 0 := short_block dw (by
    have h1 := (pow_dvd_pow (X-(1:K[X])) hh').trans he
    simpa using dvd_sub h1 (dvd_mul_of_dvd_right (dvd_add hu (dvd_mul_of_dvd_right hf l)) 2))
  rw [hw0,mul_zero] at hw
  exact eq_neg_of_add_eq_zero_left hw

theorem no_wrap_correction (hh : 0 < h) (hh' : h ≤ p)
    {u v f l : K[X]} {d : ℕ}
    (htwo : (2 : K) ≠ 0) (hf : f ≠ 0)
    (du : u.natDegree < p+h) (dv : v.natDegree < p-1) (df : f.natDegree < p-1)
    (hu0 : (X-1)^h ∣ u) (hf0 : (X-1)^h ∣ f)
    (hdiv : f ∣ X^d * (u*v))
    (hl : derivative l = X^(p-1) - (X - 1)^(p-1))
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * u + v + 2 * (X - 1)^p * l * f) : False := by
  have hu := cancel_tail hh hh' du (by omega) hu0 hf0 hd
  exact no_first_correction htwo hf (by rw [hu,natDegree_neg]; exact dv) dv df hdiv hl hd

#print axioms cancel_tail
#print axioms no_wrap_correction

end ThreeCubesResearch.IX.Wrap
