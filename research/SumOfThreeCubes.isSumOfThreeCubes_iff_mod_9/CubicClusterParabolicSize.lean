import CubicClusterSize

/-! Two coincident leading coefficients give a two-thirds-power bound on
the spread in boxes whose second coordinate has square-root size. -/
namespace ThreeCubesResearch.CubicClusterParabolicSize
open Finset SquarefreeCubicSector PrimeDenominatorForms

private theorem leading {a b c d x y T : ℤ} (ha : a≠0)
    (hb : |b|≤T) (hc : |c|≤T) (hd : |d|≤T) (tp : 0<T)
    (yp : 0<y) (large : 6*T*y≤x) :
    x^3≤2*|form a b c d x y| := by
  have yx : y≤x := by nlinarith [mul_le_mul_of_nonneg_right (show 1≤T by omega) yp.le]
  have xp := yp.trans_le yx
  have ak : 1≤|a| := by have h := abs_pos.mpr ha;omega
  have top : x^3≤|a*x^3| := by
    rw [abs_mul,abs_of_nonneg (show 0≤x^3 by positivity)]
    simpa using mul_le_mul_of_nonneg_right ak (show 0≤x^3 by positivity)
  have err₁ : |b*x^2*y|≤T*x^2*y := by
    simp only [abs_mul,abs_of_nonneg yp.le,abs_of_nonneg (sq_nonneg x)]
    gcongr
  have err₂ : |c*x*y^2|≤T*x^2*y := by
    simp only [abs_mul,abs_of_nonneg xp.le,abs_of_nonneg (sq_nonneg y)]
    calc
      _ ≤ T*x*(x*y) := by rw [pow_two];gcongr
      _ = _ := by ring
  have err₃ : |d*y^3|≤T*x^2*y := by
    simp only [abs_mul,abs_of_nonneg (show 0≤y^3 by positivity)]
    rw [pow_succ y 2,←mul_assoc]
    gcongr
  have tri₁ := abs_add_le (b*x^2*y) (c*x*y^2)
  have tri₂ := abs_add_le (b*x^2*y+c*x*y^2) (d*y^3)
  have eqn : a*x^3=form a b c d x y-(b*x^2*y+c*x*y^2+d*y^3) := by unfold form;ring
  rw [eqn] at top
  have tri₃ := abs_sub (form a b c d x y) (b*x^2*y+c*x*y^2+d*y^3)
  have small := mul_le_mul_of_nonneg_right large (sq_nonneg x)
  nlinarith only [top,tri₁,tri₂,tri₃,small,err₁,err₂,err₃]

theorem cluster {h : ℕ} (F : Fin h → Cubic) {a b : ℤ} (ha : a≠0)
    (first : ∀ i, F i 0=a) (second : ∀ i, F i 1=b) :
    ∃ C N : ℤ, 0<C ∧ 0<N ∧ ∀ x y : ℤ, N≤y → y^2≤4*x →
      (∀ i, x^3≤2*|evaluate (F i) x y|) ∧
      ∀ i j, abs (|evaluate (F i) x y|-|evaluate (F j) x y|)^3 ≤ C*|evaluate (F i) x y|^2 := by
  classical
  let w (i : Fin h) := |F i 2|+|F i 3|
  let T := |b|+1+∑ i,w i
  have wp (i : Fin h) : 0≤w i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have sp := Finset.sum_nonneg (s:=univ) (fun i _ => wp i)
  have tp : 0<T := by dsimp [T];linarith [abs_nonneg b]
  have hb : |b|≤T := by dsimp [T];omega
  have other (i : Fin h) : |F i 2|≤T ∧ |F i 3|≤T := by
    have wi := single_le_sum (f:=w) (fun j _ => wp j) (mem_univ i)
    dsimp [T,w] at wi ⊢
    constructor <;> linarith [abs_nonneg (F i 2),abs_nonneg (F i 3),abs_nonneg b]
  refine ⟨4*(16*T)^3,24*T,by positivity,by positivity,?_⟩
  intro x y ly side
  have yp : 0<y := by omega
  have lyx : 6*T*y≤x := by nlinarith only [side,mul_le_mul_of_nonneg_right ly yp.le]
  have yx : y≤x := by nlinarith [mul_le_mul_of_nonneg_right (show 1≤T by omega) yp.le]
  have xp := yp.trans_le yx
  have size (i) : x^3≤2*|evaluate (F i) x y| := by
    unfold evaluate
    rw [first,second]
    exact leading ha hb (other i).1 (other i).2 tp yp lyx
  refine ⟨size,?_⟩
  intro i j
  let P := evaluate (F i) x y
  let Q := evaluate (F j) x y
  have diff : P-Q=(F i 2-F j 2)*x*y^2+(F i 3-F j 3)*y^3 := by
    dsimp only [P,Q,evaluate,form]
    rw [first,first,second,second];ring
  have c : |F i 2-F j 2|≤2*T := by linarith [(other i).1,(other j).1,abs_sub (F i 2) (F j 2)]
  have d : |F i 3-F j 3|≤2*T := by linarith [(other i).2,(other j).2,abs_sub (F i 3) (F j 3)]
  have raw : |P-Q|≤16*T*x^2 := by
    rw [diff]
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg xp.le,abs_of_nonneg (sq_nonneg y),
      abs_of_nonneg (show 0≤y^3 by positivity)]
    have e : |F i 3-F j 3| *y^3≤2*T*x*y^2 := by
      rw [show y^3=y*y^2 by ring,←mul_assoc]
      gcongr
    have f : |F i 2-F j 2| *x*y^2≤2*T*x*y^2 := by gcongr
    have g := mul_le_mul_of_nonneg_left side (show 0≤T*x by positivity)
    nlinarith only [e,f,g]
  have gap := (abs_abs_sub_abs_le_abs_sub P Q).trans raw
  have sz := pow_le_pow_left₀ (show 0≤x^3 by positivity) (size i) 2
  change abs (|P|-|Q|)^3≤4*(16*T)^3*|P|^2
  calc
    _ ≤ (16*T*x^2)^3 := pow_le_pow_left₀ (abs_nonneg _) gap 3
    _ = (16*T)^3*(x^3)^2 := by ring
    _ ≤ (16*T)^3*(2*|P|)^2 := mul_le_mul_of_nonneg_left sz (by positivity)
    _ = _ := by ring

#print axioms cluster
end ThreeCubesResearch.CubicClusterParabolicSize
