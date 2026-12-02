import RepeatedPoleSlopes
import SquarefreePoleContent
import Mathlib.Algebra.Polynomial.Homogenize

/-! Squarefree reduced denominators on a chart with a repeated nonrational
pole force a bounded value of its repeated binary factor. When the residual
factor is coprime, its size controls the height of every such rational slope.
There are uniformly O(k+1) possible slopes up to exact denominator 2^k. -/
noncomputable section
namespace ThreeCubesResearch.RepeatedPoleChartCount
open Finset Polynomial Filter
open scoped Classical

def value (f : ℤ[X]) (q : ℚ) : ℤ :=
  MvPolynomial.eval ![q.num,(q.den:ℤ)] (f.homogenize f.natDegree)

def toComplex (f : ℤ[X]) := f.map (Int.castRingHom ℂ)

theorem value_size (f : ℤ[X]) (q : ℚ) :
    (q.den:ℝ)^f.natDegree*‖(toComplex f).eval (q:ℂ)‖=(value f q).natAbs := by
  let cast := Int.castRingHom ℂ
  let pair : Fin 2 → ℤ := ![q.num,(q.den:ℤ)]
  have deg : (f.map cast).natDegree≤f.natDegree := natDegree_map_le
  have eqn : (value f q:ℂ)=(toComplex f).eval (q:ℂ)*(q.den:ℂ)^f.natDegree := by
    change cast (MvPolynomial.eval pair _) = _
    rw [MvPolynomial.map_eval,←homogenize_map,eval_homogenize deg]
    · simp [pair,cast,toComplex,Rat.cast_def]
    · simp [pair,cast,q.den_ne_zero]
  have ab : ‖(value f q:ℂ)‖=((value f q).natAbs:ℝ) := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,←Int.cast_abs]
    rw [←Int.natCast_natAbs,Int.cast_natCast]
  rw [eqn,norm_mul,norm_pow,Complex.norm_natCast,mul_comm] at ab
  exact ab

private theorem positive_minimum {f h : ℂ[X]} (degree : 0<f.natDegree) (cop : IsCoprime f h) :
    ∃ e : ℝ, 0<e ∧ ∀ t : ℂ, e≤‖f.eval t‖+‖h.eval t‖ := by
  have go := f.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp degree) tendsto_norm_cocompact_atTop
  have total := tendsto_atTop_mono (fun z : ℂ => le_add_of_nonneg_right (norm_nonneg (h.eval z))) go
  obtain ⟨z,least⟩ := (f.continuous.norm.add h.continuous.norm).exists_forall_le total
  refine ⟨_,?_,least⟩
  by_contra! notpos
  change ‖f.eval z‖+‖h.eval z‖≤0 at notpos
  have zero₁ : f.eval z=0 := norm_le_zero_iff.mp (by linarith only [notpos,norm_nonneg (h.eval z)])
  have zero₂ : h.eval z=0 := norm_le_zero_iff.mp (by linarith only [notpos,norm_nonneg (f.eval z)])
  obtain ⟨a,b,bez⟩ := cop
  have one := congrArg (eval z) bez
  simp [zero₁,zero₂] at one

def Occurs (f h : ℤ[X]) (c R : ℤ) (j : ℕ) (q : ℚ) (D : ℕ) : Prop :=
  Squarefree D ∧ ∃ g : ℤ, g≠0 ∧ g∣R ∧ c*(value f q)^(j+2)*value h q=g*(D:ℤ)

private theorem factor_bounds {f h : ℤ[X]} {c R : ℤ} {j D : ℕ} {q : ℚ}
    (rn : R≠0) (occ : Occurs f h c R j q D) :
    (value f q).natAbs≤R.natAbs ∧ (value h q).natAbs≤R.natAbs*D := by
  obtain ⟨sq,g,gn,cap,eqn⟩ := occ
  have powdiv : (value f q)^2∣g*(D:ℤ) := by
    rw [←eqn]
    exact ⟨c*(value f q)^j*value h q,by rw [pow_add];ring⟩
  have fcap : value f q∣R :=
    (SquarefreePoleContent.int_divides_content (by simpa only [Int.natAbs_natCast] using sq) powdiv).trans cap
  have nonzero : c*(value f q)^(j+2)≠0 := by
    intro z
    rw [z,zero_mul] at eqn
    exact mul_ne_zero gn (by exact_mod_cast sq.ne_zero) eqn.symm
  have total := congrArg Int.natAbs eqn
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at total
  refine ⟨Int.natAbs_le_of_dvd_ne_zero fcap rn,?_⟩
  calc
    _ ≤ (c*(value f q)^(j+2)).natAbs*(value h q).natAbs :=
      Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nonzero)
    _ = g.natAbs*D := by simpa only [Int.natAbs_mul] using total
    _ ≤ _ := Nat.mul_le_mul_right D (Int.natAbs_le_of_dvd_ne_zero cap rn)

theorem logarithmic (f h : ℤ[X]) {c R : ℤ} (rn : R≠0) (j : ℕ)
    (fd : 2≤f.natDegree) (hd : 0<h.natDegree) (sep : (toComplex f).Separable)
    (cop : IsCoprime (toComplex f) (toComplex h)) :
    ∃ A B : ℕ, ∀k : ℕ, ∀ S : Finset ℚ,
      (∀q∈S, ∃D : ℕ, D≤2^k ∧ Occurs f h c R j q D) → S.card≤A*(k+B) := by
  have pos : 0<(toComplex f).natDegree := by
    rw [toComplex,natDegree_map_eq_of_injective Int.cast_injective]
    omega
  obtain ⟨e,ep,least⟩ := positive_minimum pos cop
  obtain ⟨A,slopes⟩ := RepeatedPoleSlopes.logarithmic (toComplex f) sep pos R.natAbs (by positivity)
  obtain ⟨M,cap⟩ := exists_nat_ge (2*(R.natAbs:ℝ)/e)
  have power : (M:ℝ)<(2:ℝ)^M := by exact_mod_cast (show M<2^M from Nat.lt_two_pow_self)
  refine ⟨A,M,?_⟩
  intro k S rules
  apply slopes
  intro q member
  obtain ⟨D,dsmall,occ⟩ := rules q member
  obtain ⟨fa,ha⟩ := factor_bounds rn occ
  have fq := value_size f q
  have hq := value_size h q
  have den : (1:ℝ)≤q.den := by exact_mod_cast q.den_pos
  have pad (i k : ℕ) (le : i≤k) : (q.den:ℝ)^i≤(q.den:ℝ)^k := pow_le_pow_right₀ den le
  have fsmall : (q.den:ℝ)^2*‖(toComplex f).eval (q:ℂ)‖≤R.natAbs :=
    (mul_le_mul_of_nonneg_right (pad 2 _ fd) (norm_nonneg _)).trans (fq.trans_le (by exact_mod_cast fa))
  refine ⟨?_,fsmall⟩
  have ffirst := mul_le_mul_of_nonneg_right (pad 1 _ (by omega : 1≤f.natDegree)) (norm_nonneg ((toComplex f).eval (q:ℂ)))
  have hfirst := mul_le_mul_of_nonneg_right (pad 1 _ hd) (norm_nonneg ((toComplex h).eval (q:ℂ)))
  rw [pow_one,fq] at ffirst
  rw [pow_one,hq] at hfirst
  have low := mul_le_mul_of_nonneg_left (least (q:ℂ)) (by positivity : (0:ℝ)≤q.den)
  have dreal : (D:ℝ)≤2^k := by exact_mod_cast dsmall
  have fbd : ((value f q).natAbs:ℝ)≤R.natAbs := by exact_mod_cast fa
  have hbd : ((value h q).natAbs:ℝ)≤(R.natAbs:ℝ)*D := by exact_mod_cast ha
  have de : (q.den:ℝ)*e≤(2*(R.natAbs:ℝ))*2^k := calc
    _ ≤ (q.den:ℝ)*(‖(toComplex f).eval (q:ℂ)‖+‖(toComplex h).eval (q:ℂ)‖) := low
    _ ≤ (R.natAbs:ℝ)+(R.natAbs:ℝ)*D := by rw [mul_add];exact add_le_add (ffirst.trans fbd) (hfirst.trans hbd)
    _ ≤ (R.natAbs:ℝ)*2^k+(R.natAbs:ℝ)*2^k := add_le_add
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))
      (mul_le_mul_of_nonneg_left dreal (by positivity))
    _ = _ := by ring
  have Mlow := (div_le_iff₀ ep).mp cap
  have upper : (q.den:ℝ)≤(M:ℝ)*2^k := (le_of_mul_le_mul_right · ep) (calc
    _ ≤ _ := de
    _ ≤ ((M:ℝ)*e)*2^k := mul_le_mul_of_nonneg_right Mlow (by positivity)
    _ = _ := by ring)
  have endp : (q.den:ℝ)<(2:ℝ)^(k+M) := by
    rw [pow_add,mul_comm]
    exact upper.trans_lt (mul_lt_mul_of_pos_right power (by positivity))
  exact_mod_cast endp

theorem denominators (f h : ℤ[X]) {c R : ℤ} (rn : R≠0) (j : ℕ)
    (fd : 2≤f.natDegree) (hd : 0<h.natDegree) (sep : (toComplex f).Separable)
    (cop : IsCoprime (toComplex f) (toComplex h)) :
    ∃ A B : ℕ, ∀ k : ℕ,
      ((range (2^k+1)).filter fun D => ∃q : ℚ, Occurs f h c R j q D).card≤A*(k+B) := by
  obtain ⟨A,B,slopes⟩ := logarithmic f h (c:=c) rn j fd hd sep cop
  let G := Icc (-|R|) |R|
  refine ⟨G.card*A,B,?_⟩
  intro k
  let S := (range (2^k+1)).filter fun D => ∃q : ℚ, Occurs f h c R j q D
  have pick (D : S) : ∃q : ℚ, Occurs f h c R j q D := (mem_filter.mp D.property).2
  choose slope spec using pick
  let Q := S.attach.image slope
  have count : Q.card≤A*(k+B) := by
    apply slopes
    intro q member
    obtain ⟨D,_,rfl⟩ := mem_image.mp member
    exact ⟨D,Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp D.property).1),spec D⟩
  let output (t : ℚ × ℤ) := (c*(value f t.1)^(j+2)*value h t.1 / t.2).natAbs
  have covered : S ⊆ (Q ×ˢ G).image output := by
    intro D member
    let a : S := ⟨D,member⟩
    obtain ⟨_,g,gn,div,raw⟩ := spec a
    have gr : |g|≤|R| := by
      simpa only [←Int.natCast_natAbs] using
        (show (g.natAbs:ℤ)≤(R.natAbs:ℤ) by exact_mod_cast Int.natAbs_le_of_dvd_ne_zero div rn)
    refine mem_image.mpr ⟨(slope a,g),mem_product.mpr
      ⟨mem_image.mpr ⟨a,mem_attach ..,rfl⟩,mem_Icc.mpr (abs_le.mp gr)⟩,?_⟩
    simp [output,raw,Int.mul_ediv_cancel_left _ gn,a]
  change S.card≤_
  calc
    _ ≤ (Q ×ˢ G).card := (card_le_card covered).trans card_image_le
    _ = G.card*Q.card := by rw [card_product,Nat.mul_comm]
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ count

#print axioms denominators
#print axioms value_size
#print axioms logarithmic
end ThreeCubesResearch.RepeatedPoleChartCount
