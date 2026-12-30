import Dec30IXAxisDescent

/-! Producing a common linear factor by three small cross evaluations. -/
namespace ThreeCubesResearch.IX.Axis

open Polynomial

structure Pair where
  num : ℤ[X]
  den : ℤ[X]

noncomputable def wedge (P Q : Pair) : ℤ[X] := P.num*Q.den - Q.num*P.den

noncomputable def combine (P Q R : Pair) (i j k : ℤ) : Pair where
  num := C i*P.num - C j*Q.num + C k*R.num
  den := C i*P.den - C j*Q.den + C k*R.den

def bounded (P Q : Pair) (B M x : ℤ) : Prop :=
  B ∣ (wedge P Q).eval x ∧ |(wedge P Q).eval x| ≤ B*M

theorem extract_minor {P Q : Pair} {B M x : ℤ}
    (hb : 0 < B) (h : bounded P Q B M x) :
    ∃ i, P.num.eval x*Q.den.eval x - Q.num.eval x*P.den.eval x = B*i ∧ |i| ≤ M := by
  obtain ⟨⟨i,hi⟩,hM⟩ := h
  rw [hi,abs_mul,abs_of_pos hb] at hM
  refine ⟨i,?_,(mul_le_mul_iff_right₀ hb).mp hM⟩
  simpa only [wedge,eval_sub,eval_mul] using hi

/-- A nonzero row combination with a common factor X-x.
The bounded-evaluation inputs are used at just one direction. -/
theorem drop_three {P Q R : Pair} {B M x : ℤ} (hb : 0 < B)
    (hi : bounded Q R B M x) (hj : bounded P R B M x) (hk : bounded P Q B M x)
    (hn : (wedge P Q).eval x ≠ 0)
    (indep : ∀ i j k, k ≠ 0 → (combine P Q R i j k).num ≠ 0 ∨ (combine P Q R i j k).den ≠ 0) :
    ∃ i j k, k ≠ 0 ∧ |i| ≤ M ∧ |j| ≤ M ∧ |k| ≤ M ∧
      ((combine P Q R i j k).num ≠ 0 ∨ (combine P Q R i j k).den ≠ 0) ∧
      X-C x ∣ (combine P Q R i j k).num ∧ X-C x ∣ (combine P Q R i j k).den := by
  obtain ⟨i,h1,b1⟩ := extract_minor hb hi
  obtain ⟨j,h2,b2⟩ := extract_minor hb hj
  obtain ⟨k,h3,b3⟩ := extract_minor hb hk
  have hne : k ≠ 0 := by
    simp only [wedge,eval_sub,eval_mul] at hn
    exact fun h => hn (by rw [h3,h,mul_zero])
  obtain ⟨hd,ha⟩ := from_cross hb.ne' h1 h2 h3
  refine ⟨i,j,k,hne,b1,b2,b3,indep i j k hne,?_,?_⟩
  · rw [dvd_iff_isRoot,IsRoot.def]
    simp only [combine,eval_add,eval_sub,eval_mul,eval_C]
    linear_combination ha
  · rw [dvd_iff_isRoot,IsRoot.def]
    simp only [combine,eval_add,eval_sub,eval_mul,eval_C]
    linear_combination hd

#print axioms extract_minor
#print axioms drop_three

end ThreeCubesResearch.IX.Axis
