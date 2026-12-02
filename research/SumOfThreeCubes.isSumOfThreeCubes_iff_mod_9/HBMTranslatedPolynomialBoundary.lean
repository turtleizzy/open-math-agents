import HBMTranslatedGridBoundary
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The polynomial boundary lemma for the HBM good-cube reduction. All
partial derivatives refer to an actual multivariate polynomial. Homogeneous
cubic levels separated from zero satisfy the gradient condition by Euler. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPolynomialBoundary
open Finset HBMTranslatedGridBoundary
open scoped Polynomial Classical
variable {n : ℕ}
abbrev Form (n : ℕ) := MvPolynomial (Fin n) ℝ

def line (j : Fin n) (a : Grid n) : Form n→+*ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i=j then Polynomial.X else Polynomial.C (a i:ℝ))

def atGrid (p : Form n) (a : Grid n) := MvPolynomial.eval (fun i => (a i:ℝ)) p

@[simp] theorem line_C (j : Fin n) (a : Grid n) (c : ℝ) : line j a (MvPolynomial.C c)=Polynomial.C c := by simp [line]
@[simp] theorem line_X (j : Fin n) (a : Grid n) (i : Fin n) : line j a (MvPolynomial.X i)=
    (if i=j then Polynomial.X else Polynomial.C (a i:ℝ)) := by simp [line]

theorem line_eval (p : Form n) (j : Fin n) (a y : Grid n) (agree : ∀ i,i≠j → y i=a i) :
    (line j a p).eval (y j:ℝ)=atGrid p y := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [atGrid]
  | add p q hp hq => simpa only [map_add,Polynomial.eval_add,atGrid] using congrArg₂ (·+·) hp hq
  | mul_X p k h =>
    rw [map_mul,Polynomial.eval_mul,h,line_X]
    dsimp only [atGrid];rw [map_mul,MvPolynomial.eval_X]
    by_cases e : k=j <;> simp [e,agree]

theorem line_derivative (p : Form n) (j : Fin n) (a : Grid n) :
    (line j a p).derivative=line j a (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p k h =>
    rw [map_mul,Polynomial.derivative_mul,h,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,line_X]
    by_cases e : k=j
    · subst k;simp
    · simp [e,MvPolynomial.pderiv_X_of_ne e]

theorem line_degrees (p : Form n) : ∃ d : ℕ,∀ j a,(line j a p).natDegree≤d := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun j a => by simp⟩
  | add p q hp hq =>
    obtain ⟨d,bd⟩ := hp;obtain ⟨k,bk⟩ := hq
    exact ⟨max d k,fun j a => by rw [map_add];exact Polynomial.natDegree_add_le_of_le (bd j a) (bk j a)⟩
  | mul_X p i hp =>
    obtain ⟨d,bd⟩ := hp
    refine ⟨d+1,fun j a => ?_⟩
    rw [map_mul,line_X]
    apply Polynomial.natDegree_mul_le_of_le (bd j a)
    split_ifs <;> simp

/-- A fixed real polynomial has only O((2T+1)^(n−1)) lattice vertices in
any strip whose half-width is at most a fixed multiple of a guaranteed
partial derivative at each vertex. The center and gradient scale may vary. -/
theorem regular (p : Form n) (B H : ℝ) (bp : 0<B) :
    ∃ C : ℕ,∀ (T : ℕ) (U : Finset (Grid n)) (s z : ℝ),0<s →
    (∀ x∈U,∀ i,(x i).natAbs≤T) → (∀ x∈U,|atGrid p x-z|≤H*s) →
    (∀ x∈U,∃ j,B*s≤|atGrid (MvPolynomial.pderiv j p) x|) → U.card≤C*(2*T+1)^(n-1) := by
  obtain ⟨d,dd⟩ := line_degrees p
  let m := ⌈(d+1:ℕ)*(2*H)/B⌉₊+1
  have mp : 0<m := Nat.succ_pos _
  have budget : (d+1:ℕ)*(2*H)<(m:ℝ)*B := by
    apply (div_lt_iff₀ bp).1
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self _))
  refine ⟨n*(m*d),fun T U s z sp ht thin grad => ?_⟩
  have b : (d+1:ℕ)*(2*(H*s))<(m:ℝ)*(B*s) := by linarith only [mul_lt_mul_of_pos_right budget sp]
  have est := boundary U T d m mp b z (fun x i => atGrid (MvPolynomial.pderiv i p) x) ht grad
    (fun j x _ => ⟨line j x p,dd j x,fun y hy eq => ⟨(line_eval p j x y eq).symm ▸ thin y hy,
      by rw [line_derivative,line_eval _ _ _ _ eq]⟩⟩)
  exact est.trans_eq (by ring)

/-- In particular every independently shifted level of a homogeneous cubic
away from its zero locus, including a cubic norm form, has O(T^(n−1))
vertices in a strip of thickness H*T² in value. -/
theorem cubic (p : Form n) (hom : p.IsHomogeneous 3) (B H : ℝ) (bp : 0<B) :
    ∃ C : ℕ,∀ (T : ℕ),0<T → ∀ (U : Finset (Grid n)) (z : ℝ),
    (∀ x∈U,∀ i,(x i).natAbs≤T) → (∀ x∈U,|atGrid p x-z|≤H*(T:ℝ)^2) →
    (∀ x∈U,B*(T:ℝ)^3≤|atGrid p x|) → U.card≤C*(2*T+1)^(n-1) := by
  let c := B/((n:ℝ)+1)
  have cp : 0<c := div_pos bp (by positivity)
  obtain ⟨C,Cbd⟩ := regular p c H cp
  refine ⟨C,?_⟩
  intro T tpos U z height thin mass
  have tp : 0<(T:ℝ) := by exact_mod_cast tpos
  apply Cbd T U ((T:ℝ)^2) z (sq_pos_of_pos tp) height thin
  intro x hx
  have e := congrArg (MvPolynomial.eval (fun i => (x i:ℝ))) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,MvPolynomial.eval_X,nsmul_eq_mul,map_natCast] at e
  change (∑ i,(x i:ℝ)*atGrid (MvPolynomial.pderiv i p) x)=3*atGrid p x at e
  by_contra! small
  have up : |∑ i,(x i:ℝ)*atGrid (MvPolynomial.pderiv i p) x|≤(n:ℝ)*((T:ℝ)*(c*(T:ℝ)^2)) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin n,(T:ℝ)*(c*(T:ℝ)^2) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        apply mul_le_mul _ (small i).le (abs_nonneg _) (Nat.cast_nonneg _)
        simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le.2 (height x hx i) : ((x i).natAbs:ℝ)≤T)
      _ = _ := by simp
  rw [e,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at up
  have bd := (mul_le_mul_of_nonneg_left (mass x hx) (by norm_num : (0:ℝ)≤3)).trans up
  have cn : (n:ℝ)*c<B := by
    have ch : ((n:ℝ)+1)*c=B := by dsimp [c];field_simp
    linarith
  have gt := mul_lt_mul_of_pos_right cn (pow_pos tp 3)
  nlinarith only [bd,gt,mul_pos bp (pow_pos tp 3)]

#print axioms cubic
#print axioms regular
end ThreeCubesResearch.HBMTranslatedPolynomialBoundary
