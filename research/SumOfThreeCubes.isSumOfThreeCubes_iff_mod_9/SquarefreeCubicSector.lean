import SquarefreeCubicDeformation

/-! Simultaneous squarefree deformation in an oriented real sector.
A finite list of strict cubic inequalities at a primitive integral ray defines
the sector. One integral shear works for the whole list. -/
namespace ThreeCubesResearch.SquarefreeCubicSector

open Finset PrimeDenominatorForms

abbrev Cubic := Fin 4 → ℤ

def evaluate (f : Cubic) (x y : ℤ) := form (f 0) (f 1) (f 2) (f 3) x y

def polar (f : Cubic) (r s t w : ℤ) :=
  3*f 0*r^2*t + f 1*(r^2*w+2*r*t*s) + f 2*(2*r*s*w+t*s^2) + 3*f 3*s^2*w

def pullback (f : Cubic) (r s t w : ℤ) : Cubic :=
  ![evaluate f r s, polar f r s t w, polar f t w r s, evaluate f t w]

theorem evaluate_pullback (f : Cubic) (r s t w x y : ℤ) :
    evaluate (pullback f r s t w) x y = evaluate f (r*x+t*y) (s*x+w*y) := by
  simp [pullback,evaluate,polar,form]
  ring

private theorem irred_change (f : Cubic) (r s t w : ℤ) (det : r*w-t*s=1)
    (lead : f 0 ≠ 0) (irr : Irreducible (polynomial (f 0) (f 1) (f 2) (f 3)))
    (first : evaluate f r s ≠ 0) :
    let g := pullback f r s t w
    Irreducible (polynomial (g 0) (g 1) (g 2) (g 3)) := by
  apply irred_of_nonzero first
  intro x y hy
  change evaluate (pullback f r s t w) x y ≠ 0
  rw [evaluate_pullback]
  by_cases h : s*x+w*y=0
  · have hx : r*x+t*y ≠ 0 := by
      intro h'
      apply hy
      linear_combination y*(-det) + r*h - s*h'
    simpa [evaluate,form,h] using mul_ne_zero lead (pow_ne_zero 3 hx)
  · exact SquarefreeCubicParameters.integer_value_ne_zero lead irr _ _ h

private theorem shear_lower (f : Cubic) (K x y : ℤ) (ha : 0<f 0)
    (hK : |f 1|+|f 2|+|f 3|+1 ≤ K) (hx : 1≤x) (hy : 0≤y) :
    x ≤ evaluate f (x+K*y) y := by
  let t := x+K*y
  have K1 : 1≤K := by linarith [abs_nonneg (f 1),abs_nonneg (f 2),abs_nonneg (f 3)]
  have y_le : y ≤ t := by dsimp [t]; nlinarith
  have t1 : 1 ≤ t := by dsimp [t]; nlinarith
  have t0 : 0 ≤ t := by omega
  have h₁ : -( |f 1| *t^2*y) ≤ f 1*t^2*y := by
    rw [← neg_mul,← neg_mul]; gcongr; exact neg_abs_le _
  have h₂ : -( |f 2| *t^2*y) ≤ f 2*t*y^2 := by
    calc
      _ ≤ -(|f 2| *t*y^2) := by
        apply neg_le_neg
        have k := mul_le_mul_of_nonneg_left y_le (show 0≤ |f 2| *t*y by positivity)
        linarith only [k]
      _ ≤ _ := by rw [← neg_mul,← neg_mul]; gcongr; exact neg_abs_le _
  have h₃ : -( |f 3| *t^2*y) ≤ f 3*y^3 := by
    calc
      _ ≤ -(|f 3| *y^3) := by
        apply neg_le_neg
        have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy y_le 2)
          (show 0≤ |f 3| *y by positivity)
        linarith only [k]
      _ ≤ _ := by rw [← neg_mul]; gcongr; exact neg_abs_le _
  have leading : t^3 ≤ f 0*t^3 := le_mul_of_one_le_left (by positivity) (by omega)
  have gap := mul_le_mul_of_nonneg_right hK hy
  have gap' : x ≤ t-(|f 1|+|f 2|+|f 3|)*y := by dsimp [t]; linarith only [gap,hy]
  have tg := mul_le_mul_of_nonneg_left gap' (sq_nonneg t)
  have xg := le_mul_of_one_le_left (show 0≤x by omega) (one_le_pow₀ t1 (n:=2))
  change x ≤ f 0*t^3+f 1*t^2*y+f 2*t*y^2+f 3*y^3
  linarith only [h₁,h₂,h₃,leading,tg,xg]

/-- Preserve all fixed divisors, squarefree quotients, congruences, and strict
cubic inequalities at once. The values of the inequality forms grow without bound. -/
theorem deform {k e : ℕ} (hk : 0<k) (F : Fin k → Cubic) (H : Fin e → Cubic)
    (lead : ∀ i, F i 0 ≠ 0)
    (irr : ∀ i, Irreducible (polynomial (F i 0) (F i 1) (F i 2) (F i 3)))
    (r s : ℤ) (prim : IsCoprime r s) (C : Fin k → ℕ) (D : Fin k → ℤ)
    (positive : ∀ i, 0<C i) (base : ∀ i, evaluate (F i) r s = (C i:ℤ)*D i)
    (sq : ∀ i, Squarefree (D i).natAbs) (sector : ∀ j, 0<evaluate (H j) r s)
    {M : ℕ} (hM : 0<M) (L : ℕ) :
    ∃ (x y : ℤ) (W : Fin k → ℤ), IsCoprime x y ∧
      x ≡ r [ZMOD (M:ℤ)] ∧ y ≡ s [ZMOD (M:ℤ)] ∧
      (∀ j, (L:ℤ)<evaluate (H j) x y) ∧ ∀ i,
        evaluate (F i) x y = (C i:ℤ)*W i ∧ Squarefree (W i).natAbs ∧
        W i ≡ D i [ZMOD (M:ℤ)] ∧
        ∀ p : ℕ, p.Prime → p≤L → (p:ℤ) ∣ W i → (p:ℤ) ∣ D i := by
  classical
  obtain ⟨v,w,bez⟩ := prim
  let G (j : Fin e) := pullback (H j) r s (-w) v
  let size (j : Fin e) := |G j 1|+|G j 2|+|G j 3|+1
  let K := ∑ j, size j
  let t := K*r-w
  let l := K*s+v
  let P (i : Fin k) := pullback (F i) r s t l
  have det : r*l-t*s=1 := by dsimp [t,l]; linear_combination bez
  have first (i : Fin k) : evaluate (F i) r s ≠ 0 := by
    rw [base]
    exact mul_ne_zero (by exact_mod_cast (positive i).ne')
      (fun h => (sq i).ne_zero (by simp [h]))
  have raw (i : Fin k) : evaluate (P i) 1 0 = (C i:ℤ)*D i := by
    simpa [P,evaluate_pullback] using base i
  obtain ⟨u,y,W,lu,_,_,_,cp,ru,ry,all⟩ :=
    SquarefreeCubicDeformation.deform hk (fun i => P i 0) (fun i => P i 1)
      (fun i => P i 2) (fun i => P i 3) first
      (fun i => irred_change _ _ _ _ _ det (lead i) (irr i) (first i))
      1 0 (by decide) C D positive raw sq M L hM
  have ru' : (u:ℤ) ≡ 1 [ZMOD (M:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr ru
  have ry' : (y:ℤ) ≡ 0 [ZMOD (M:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr ry
  refine ⟨r*u+t*y,s*u+l*y,W,?_,?_,?_,?_,?_⟩
  · obtain ⟨a,b,eq⟩ := (Nat.isCoprime_iff_coprime.mpr cp : IsCoprime (u:ℤ) (y:ℤ))
    refine ⟨a*l-b*s,b*r-a*t,?_⟩
    linear_combination (a*(u:ℤ)+b*y)*det + eq
  · simpa using (ru'.mul_left r).add (ry'.mul_left t)
  · simpa using (ru'.mul_left s).add (ry'.mul_left l)
  · intro j
    have hK : size j ≤ K := Finset.single_le_sum
      (f := size) (fun i _ => by dsimp [size]; positivity) (Finset.mem_univ j)
    have bound := shear_lower (G j) K u y (sector j) hK
      (by exact_mod_cast (show 1≤u by omega)) (by positivity)
    have id : evaluate (G j) ((u:ℤ)+K*y) y = evaluate (H j) (r*u+t*y) (s*u+l*y) := by
      dsimp only [G]
      rw [evaluate_pullback]
      congr 1 <;> dsimp [t,l] <;> ring
    exact (show (L:ℤ)<u by exact_mod_cast lu).trans_le (bound.trans_eq id)
  · intro i
    obtain ⟨eq,rest⟩ := all i
    exact ⟨(evaluate_pullback (F i) r s t l u y).symm.trans eq,rest⟩

#print axioms deform
end ThreeCubesResearch.SquarefreeCubicSector
