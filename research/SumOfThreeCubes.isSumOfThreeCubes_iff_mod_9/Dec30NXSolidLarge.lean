import Dec30NXSolidFace

/-! The free congruence parameter yields arbitrarily large output. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {m n K h t d v : ℤ} {Y A : Eis}

theorem arbitrarily (h : IsCoprime m n) (i : m≠0) (j : n≠0) (a b H : ℤ) :
    ∃ x : ℤ, a ≡ x [ZMOD m] ∧ b ≡ x [ZMOD n] ∧ H<x := by
  obtain ⟨x,p,q⟩ := crt h a b
  let c := m*n
  let y := x+c^2*(1+|x|+|H|)
  have e : x ≡ y [ZMOD m*n] :=
    Int.modEq_iff_dvd.mpr ⟨c*(1+|x|+|H|),by dsimp [y,c];ring⟩
  have nz : c≠0 := mul_ne_zero i j
  have r : (1:ℤ)≤c^2 := by rcases (show c≤-1 ∨ 1≤c by omega) with k|k <;> nlinarith
  have f := mul_le_mul_of_nonneg_right r (show 0≤1+|x|+|H| by positivity)
  exact ⟨y,p.trans (e.of_mul_right _),q.trans (e.of_mul_left _),by
    dsimp [y]
    linarith [neg_le_abs x,le_abs_self H]⟩

theorem estimate (e : (v+d)*v=K*t*A.re) (g : 1≤v) (i : 1≤v+d) :
    2*K*(v+d+v-3*K*t^2*A.norm) ≤ 2*K*d+2*K^2-v := by
  have a : 3*A.re^2 ≤ 6*A.norm := by
    rw [norm_formula]
    nlinarith [sq_nonneg (A.re-A.im),sq_nonneg A.im]
  have b : 3*v^2 ≤ (K*t)^2*(6*A.norm) := by
    have s := mul_le_mul_of_nonneg_left a (sq_nonneg (K*t))
    have w : v^2≤((v+d)*v)^2 := by nlinarith [mul_le_mul_of_nonneg_right i (by omega : 0≤v)]
    rw [e] at w
    nlinarith only [w,s]
  nlinarith only [b,sq_nonneg (v-K),show v≤v^2 by nlinarith]

theorem large (k : K=h*Y.norm) (w H : ℤ) (e : (v+d)*v=K*t*A.re) (f : w=K*t*A.im)
    (s : n=K+(v+d)^3+v^3-3*(v+d)^2*v+3*d*w) (p : 1≤v) (q : 1≤v+d)
    (i : 2*K*d+2*K^2+2*|K| * H<v) :
    ∃ X : Eis, ∃ z : ℤ, mark Y ≡ mark X [ZMOD t] ∧ z^3+h*X.norm=n ∧ H < |z| := by
  obtain ⟨X,u,o⟩ := row (n:=n) k e f (by simpa using s)
  refine ⟨X,_,u,o,?_⟩
  by_contra! l
  let z := v+d+v-3*K*t^2*A.norm
  have b := estimate e p q
  have a : |K*z|≤|K| * H := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left l (abs_nonneg _)
  unfold z at a
  linarith [(neg_le_abs _).trans a]

#print axioms arbitrarily
#print axioms large

end Solid

end ThreeCubesResearch.NX
