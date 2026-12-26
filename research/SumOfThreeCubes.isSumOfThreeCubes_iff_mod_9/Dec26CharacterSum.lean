import Dec26CharacterDigit

/-! Addition of the integer tests. No choice of finite-field reductions or
Jacobi sums is needed to evaluate the resulting integer congruence. -/

namespace ThreeCubesResearch.CubicPower
open EisensteinResidual QuadraticAlgebra CubicLocal RamifiedSymbol
open TripleReciprocity

def total (l : List ℕ) (C : Eis) : ℤ := (l.map fun q => digit q C).sum

lemma coeff_product {l : List ℕ} {C : Eis} {f : ℕ → Eis}
    (r : Regular l C) (h : ∀ q∈l, Value q C (f q)) :
    (l.map f).prod^3=1 ∧ (l.map f).prod.im ≡ total l C [ZMOD 3] := by
  induction l with
  | nil => simp [total]
  | cons q l ih =>
    have hq := h q (by simp)
    have hp := r q (by simp)
    obtain ⟨ht,hi⟩ := ih (fun p hp => r p (List.mem_cons_of_mem q hp))
      (fun p hp => h p (List.mem_cons_of_mem q hp))
    rw [List.map_cons,List.prod_cons]
    refine ⟨by rw [mul_pow,cube_one hq,ht,one_mul],?_⟩
    apply (im_prod (cube_one hq) ht).trans
    change (f q).im + (l.map f).prod.im ≡ digit q C + total l C [ZMOD 3]
    rw [digit_value hp.1 hp.2 hq]
    exact Int.ModEq.add_left _ hi

theorem zero_total {l : List ℕ} {C : Eis} (r : Regular l C) (h : Balanced l C) :
    3 ∣ total l C := by
  obtain ⟨f,hf,he⟩ := h
  have hh := (coeff_product r hf).2
  rw [he,im_one] at hh
  simpa using Int.modEq_iff_dvd.mp hh

theorem test_direct {n t a b z : ℤ} {l : List ℕ}
    (ha : ¬3∣a) (hb : 3∣b) (ht : t≠0) (eq : a^3+b^3+z^3=n*t^3)
    (hl : ∀ q∈l, Nat.Prime q) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (cop : IsCoprime n (a^2-a*b+b^2)) :
    3 ∣ total l (plain a b) := by
  apply zero_total _ (unrotated ha hb ht eq hl hn cop)
  rw [← norm_plain] at cop
  exact regular hl hn cop

theorem test_hard {n t a b z : ℤ} {l : List ℕ}
    (hd : Hard n) (ht : ¬3∣t) (eq : a^3+b^3+z^3=n*t^3)
    (hl : ∀ q∈l, Nat.Prime q) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (cop : IsCoprime n (a^2-a*b+b^2)) :
    3 ∣ total l (factor a b) := by
  apply zero_total _ (homogeneous hd ht eq hl hn cop)
  rw [← norm_factor] at cop
  exact regular hl hn cop

#print axioms test_direct
#print axioms test_hard
end ThreeCubesResearch.CubicPower
