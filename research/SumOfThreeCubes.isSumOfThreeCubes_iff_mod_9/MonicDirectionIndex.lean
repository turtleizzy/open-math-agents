import MonicLineCubicFields
import Mathlib.Data.Nat.Squarefree

/-! The positive branch discriminant and the index of a root. -/
namespace ThreeCubesResearch.MonicDirectionIndex

open MonicLineCubicFields

theorem square_part {a d m : ℤ} (ha : 0 < a) (hd : 0 < d) (hm : 0 < m)
    (hs : Squarefree d) (h : a^2 ∣ d*m^2) : a ∣ m := by
  have ha' : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha.ne'
  have hd' : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd.ne'
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm.ne'
  have h' := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_pow, Int.natAbs_mul] at h'
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd ha' hm').mp
  intro p
  have hp := ((Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha')
    (mul_ne_zero hd' (pow_ne_zero 2 hm'))).mpr h') p
  have h1 := (Nat.squarefree_iff_factorization_le_one hd').mp (Int.squarefree_natAbs.mpr hs) p
  simp [Nat.factorization_mul hd' (pow_ne_zero 2 hm'), Nat.factorization_pow] at hp
  omega

theorem index_equivalence {A u d m : ℤ} (hd : 0 < d) (hm : 0 < m) (hs : Squarefree d)
    (hQ : A^2-32*u^3=d*m^2) :
    (∃ t : ℤ, t^3-6*u*t=A) ↔ ∃ b : ℤ, 0 < b ∧ m=d*b^3+6*u*b := by
  constructor
  · rintro ⟨t, rfl⟩
    let q := t^2-8*u
    let a := t^2-2*u
    have hf : q*a^2=d*m^2 := by unfold q a; linear_combination hQ
    have hq : 0 < q := by
      have : 0 < q*a^2 := hf ▸ mul_pos hd (sq_pos_of_pos hm)
      exact pos_of_mul_pos_left this (sq_nonneg a)
    have ha : 0 < a := by dsimp [q] at hq; dsimp [a]; nlinarith [sq_nonneg t]
    obtain ⟨b,hb⟩ := square_part ha hd hm hs ⟨q,by rw [← hf]; ring⟩
    have bp : 0 < b := by rw [hb] at hm; exact pos_of_mul_pos_right hm ha.le
    have he : q=d*b^2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
      rw [hf,hb]; ring
    refine ⟨b,bp,?_⟩
    dsimp [q] at he
    dsimp [a] at hb
    linear_combination hb + b*he
  · rintro ⟨b,hb, h⟩
    let q := d*b^2
    have hq : 0 < q := mul_pos hd (sq_pos_of_pos hb)
    have ha : 0 < q+6*u := by
      have : m=(q+6*u)*b := by dsimp [q]; linear_combination h
      rw [this] at hm
      exact pos_of_mul_pos_left hm hb.le
    have hk : 0 < q+2*u := by omega
    have hi : A^2=(q+2*u)^2*(q+8*u) := by
      dsimp [q]; rw [h] at hQ; linear_combination hQ
    obtain ⟨t,ht⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp (Dvd.intro (q+8*u) hi.symm)
    have ht2 : t^2=q+8*u := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
      rw [← hi, ht]; ring
    refine ⟨t,?_⟩
    linear_combination t*ht2-ht

theorem index_bound {A u d m b : ℤ} (hd : 0 < d) (hm : 0 < m) (hb : 0 < b)
    (hQ : A^2-32*u^3=d*m^2) (h : m=d*b^3+6*u*b) : d*b^3 ≤ 4*m := by
  let q := d*b^2
  have hq : 0 < q := mul_pos hd (sq_pos_of_pos hb)
  have ha : 0 < q+6*u := by
    have : m=(q+6*u)*b := by dsimp [q]; linear_combination h
    rw [this] at hm
    exact pos_of_mul_pos_left hm hb.le
  have hk : 0 < q+2*u := by omega
  have hi : A^2=(q+2*u)^2*(q+8*u) := by
    dsimp [q]; rw [h] at hQ; linear_combination hQ
  have hreal : 0 ≤ q+8*u := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hk)
    rw [← hi]; exact sq_nonneg A
  have hp := mul_nonneg hb.le hreal
  dsimp [q] at hp
  nlinarith only [h,hp]

theorem critical {A u d m : ℤ} (hd : 0 < d) (hm : 0 < m) (hs : Squarefree d)
    (hQ : A^2-32*u^3=d*m^2) (cut : m < 2*d) :
    (∃ t : ℤ, t^3-6*u*t=A) ↔ m=d+6*u := by
  rw [index_equivalence hd hm hs hQ]
  constructor
  · rintro ⟨b,hb,h⟩
    have hb' := index_bound hd hm hb hQ h
    have : b=1 := by
      by_contra hn
      have h2 : (2:ℤ) ≤ b := by omega
      have h3 : d*2^3 ≤ d*b^3 := by gcongr
      omega
    simpa [this] using h
  · intro h
    exact ⟨1,by decide,by simpa using h⟩

theorem level_105 : mirror (105:ℤ) 1 (-11)=97*31^2 ∧
    (31:ℤ)=97+6*(1*(-11)) ∧ level (1:ℤ) (-11) (-3)=105 := by decide +kernel

#print axioms index_bound
#print axioms critical
#print axioms level_105
#print axioms square_part
#print axioms index_equivalence
end ThreeCubesResearch.MonicDirectionIndex
