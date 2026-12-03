import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic

/-! Arithmetic of the rational noncuspidal rows of X₀(15) and X₀(21). -/
namespace ThreeCubesResearch.TotalCyclicIsogenyRows
open Polynomial

structure Entry where
  invariant : ℚ
  parameter : ℚ
  numerator : ℤ
  denominator : ℤ
  total : ℕ
  level : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

/-- The first four entries belong to X₀(15) and the last four to X₀(21).
The last four columns give the integral cubic cofactor of the modular quartic. -/
def entry : Fin 8 → Entry := ![
  ⟨-25/2, -2, 1, 25, 5, 5, 2, 68, 404, 729⟩,
  ⟨-349938025/8, -729/2, 241, 225, 15, 3615, 4, -1314, 480033, 8⟩,
  ⟨-121945/32, -32, 29, 5, 5, 725, 32, 128, 4544, 729⟩,
  ⟨46969655/32768, -729/32, -211, 45, 15, -15825, 1024, 13536, -31887, 32768⟩,
  ⟨-189613868625/128, -1152, 383, 375, 15, 3447, 128, -142848, 164595456, 81⟩,
  ⟨3375/2, -18, -5, 3, 3, -45, 2, 36, -108, 81⟩,
  ⟨-140625/8, -81/2, 25, 9, 3, 75, 4, -18, 1809, 72⟩,
  ⟨-1159088625/2097152, -81/128, 101, 1125, 15, 303, 16384, 579456, 4056993, 18874368⟩]

private def cubic {R : Type*} [CommRing R] (a b c d : ℤ) (x : R) : R :=
  a*x^3+b*x^2+c*x+d

private lemma no_rational_root (a b c d : ℤ)
    (cert : ∀ x : ZMod 7, cubic 1 b (a*c) (a^2*d) x ≠ 0) (x : ℚ) :
    cubic a b c d x ≠ 0 := by
  intro hx
  let P : ℤ[X] := X^3+C b*X^2+C (a*c)*X+C (a^2*d)
  have mon : P.Monic := by dsimp [P]; monicity!
  have root : aeval ((a:ℚ)*x) P=0 := by
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C]
    unfold cubic at hx
    linear_combination (a:ℚ)^2*hx
  obtain ⟨z, h, _⟩ := exists_integer_of_is_root_of_monic mon root
  change (a:ℚ)*x=(z:ℚ) at h
  have hz : cubic 1 b (a*c) (a^2*d) (z:ℚ)=0 := by
    rw [←h]; unfold cubic at *
    push_cast; linear_combination (a:ℚ)^2*hx
  have hi : cubic 1 b (a*c) (a^2*d) z=0 := by
    unfold cubic at *; exact_mod_cast hz
  apply cert (z:ZMod 7)
  simpa [cubic] using congrArg (fun k : ℤ => (k:ZMod 7)) hi

private lemma cofactor_test : ∀ i : Fin 8, ∀ z : ZMod 7,
    cubic 1 (entry i).b ((entry i).a*(entry i).c)
      ((entry i).a^2*(entry i).d) z ≠ 0 := by decide

private lemma factorization (i : Fin 8) (t : ℚ) :
    (entry i).a*((t+3)^3*(t+27)-(entry i).invariant*t) =
      (t-(entry i).parameter)*cubic (entry i).a (entry i).b (entry i).c (entry i).d t := by
  fin_cases i <;> norm_num [entry,cubic,Matrix.cons_val_succ] <;> ring

/-- Each published invariant has exactly one rational modular parameter. -/
theorem parameter_iff (i : Fin 8) (t : ℚ) :
    (entry i).invariant*t=(t+3)^3*(t+27) ↔ t=(entry i).parameter := by
  constructor
  · intro h
    have f := factorization i t
    rw [←h,sub_self,mul_zero] at f
    exact sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_right
      (no_rational_root _ _ _ _ (cofactor_test i) _))
  · rintro rfl
    have h : ∀ j : Fin 8, (entry j).invariant*(entry j).parameter =
        ((entry j).parameter+3)^3*((entry j).parameter+27) := by decide +kernel
    exact h i

def ratio (i : Fin 8) : ℚ := (entry i).numerator/(entry i).denominator

private lemma row_arithmetic : ∀ i : Fin 8,
    (entry i).parameter+27 ≠ 0 ∧
    ratio i*((entry i).parameter+27)=(entry i).parameter+3 ∧
    ratio i ≠ 0 ∧ (entry i).denominator ≠ 0 ∧
    ratio i*(entry i).total^3=(entry i).level ∧ (entry i).invariant ≠ 0 := by decide +kernel

/-- Normalized rational level of any nonzero total whose invariant is in the table. -/
theorem level_equation (i : Fin 8) {n s t : ℚ}
    (modular : (entry i).invariant*t=(t+3)^3*(t+27))
    (plane : n*(t+27)=s^3*(t+3)) : n=ratio i*s^3 := by
  rw [(parameter_iff i t).mp modular] at plane
  obtain ⟨hn,he,_⟩ := row_arithmetic i
  apply mul_right_cancel₀ hn
  linear_combination plane - s^3*he

private def cubeTest (r : ℚ) : Bool :=
  decide ((Nat.nthRoot 3 r.num.natAbs)^3=r.num.natAbs ∧
          (Nat.nthRoot 3 r.den)^3=r.den)

private lemma test_power (q : ℚ) : cubeTest (q^3) = true := by
  simp [cubeTest, Rat.num_pow, Rat.den_pow, Int.natAbs_pow, Nat.nthRoot_pow]

private lemma cube_separation : ∀ i j : Fin 8, cubeTest (ratio i/ratio j)=true → i=j := by
  decide +kernel

/-- All eight level ratios lie in distinct rational cube classes. -/
theorem cube_class_injective {i j : Fin 8} {u : ℚ} (h : ratio i/ratio j=u^3) : i=j :=
  cube_separation i j (h ▸ test_power u)

/-- Two rational total planes of the same nonzero rational target in the eight-row list coincide. -/
theorem same_target_same_total {i j : Fin 8} {n s v t u : ℚ} (hn : n ≠ 0)
    (mi : (entry i).invariant*t=(t+3)^3*(t+27)) (pi : n*(t+27)=s^3*(t+3))
    (mj : (entry j).invariant*u=(u+3)^3*(u+27)) (pj : n*(u+27)=v^3*(u+3)) :
    s=v := by
  have hi := level_equation i mi pi
  have hj := level_equation j mj pj
  have hs : s≠0 := by rintro rfl; simp_all
  have hr := (row_arithmetic j).2.2.1
  have h : ratio i / ratio j = (v/s)^3 := by
    field_simp; linear_combination hi.symm.trans hj
  have eq := cube_class_injective h
  subst j
  have hc : s^3=v^3 := mul_left_cancel₀ hr (hi.symm.trans hj)
  exact (Odd.pow_inj (by decide : Odd 3)).mp hc

/-- The invariant of the total plane at a smooth target; this formula also covers sum zero. -/
def invariantAt (n s : ℚ) : ℚ := 110592*n^3*s^3 / ((s^3-n)^3*(9*n-s^3))

private lemma total_parameter {n s : ℚ} (h : s^3 ≠ n) (k : 9*n ≠ s^3) :
    let t := 3*(9*n-s^3)/(s^3-n)
    invariantAt n s * t = (t+3)^3*(t+27) ∧ n*(t+27)=s^3*(t+3) := by
  have k' : n*9-s^3 ≠ 0 := by rw [mul_comm]; exact sub_ne_zero.mpr k
  dsimp [invariantAt]
  constructor <;> field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr k] <;> ring_nf

/-- At any fixed nonzero rational level, the smooth rational totals whose j-invariant
belongs to the two finite modular lists form a subsingleton. -/
theorem equal_totals_of_invariants {n s v : ℚ} (hn : n ≠ 0)
    (hs : s^3 ≠ n) (ks : 9*n ≠ s^3) (hv : v^3 ≠ n) (kv : 9*n ≠ v^3)
    (is : ∃ i, invariantAt n s=(entry i).invariant)
    (iv : ∃ j, invariantAt n v=(entry j).invariant) : s=v := by
  obtain ⟨i,hi⟩ := is
  obtain ⟨j,hj⟩ := iv
  obtain ⟨mi,pi⟩ := total_parameter hs ks
  obtain ⟨mj,pj⟩ := total_parameter hv kv
  exact same_target_same_total hn (hi ▸ mi) pi (hj ▸ mj) pj

/-- The separate zero-total case, whose invariant is zero, is excluded by every row. -/
theorem zero_invariant_excluded (i : Fin 8) : (entry i).invariant ≠ 0 :=
  (row_arithmetic i).2.2.2.2.2

private instance total_nonzero (i : Fin 8) : NeZero (entry i).total :=
  ⟨(show ∀ j : Fin 8, (entry j).total ≠ 0 from by decide) i⟩

private lemma primitive_total_test : ∀ i : Fin 8,
    ∀ x y : ZMod (entry i).total, (entry i).denominator*y=(entry i).numerator*x^3 → x=0 := by
  decide +kernel

/-- Every integral total/level pair is exactly a cube-scaled normalized row. -/
theorem integral_normalization (i : Fin 8) {s n : ℤ} :
    (n:ℚ)=ratio i*(s:ℚ)^3 ↔
      ∃ h : ℤ, s=(entry i).total*h ∧ n=(entry i).level*h^3 := by
  have hd := (row_arithmetic i).2.2.2.1
  have hc := (row_arithmetic i).2.2.2.2.1
  constructor
  · intro h
    have eq : (entry i).denominator*n=(entry i).numerator*s^3 := by
      apply Int.cast_injective (α:=ℚ)
      push_cast
      unfold ratio at h
      field_simp at h
      linear_combination h
    have modEq := congrArg (fun k : ℤ => (k:ZMod (entry i).total)) eq
    have z := primitive_total_test i (s:ZMod _) (n:ZMod _) (by simpa using modEq)
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s _).mp z
    refine ⟨k,hk,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast; rw [h,hk]; push_cast
    linear_combination (k:ℚ)^3*hc
  · rintro ⟨k,rfl,rfl⟩
    push_cast; linear_combination -(k:ℚ)^3*hc

#print axioms parameter_iff
#print axioms integral_normalization
#print axioms cube_class_injective
#print axioms same_target_same_total
#print axioms equal_totals_of_invariants

end ThreeCubesResearch.TotalCyclicIsogenyRows
