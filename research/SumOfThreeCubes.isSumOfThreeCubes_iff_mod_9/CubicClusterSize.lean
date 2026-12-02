import CubicClusterRows

/-! Common cubic and quadratic terms give a cube-root bound on the width
of a finite cluster of cubic values. -/
namespace ThreeCubesResearch.CubicClusterSize

open Finset SquarefreeCubicSector PrimeDenominatorForms

private theorem bounds {a b c d N k : ℤ} (ha : a≠0) (nb : |b|≤N) (nc : |c|≤N)
    (nd : |d|≤N) (np : 0<N) (large : 6*N≤k) :
    k^3≤2*|form a b c d k 1| := by
  have kp : 1≤k := by omega
  have k2 : k≤k^2 := by nlinarith [mul_nonneg (show 0≤k by omega) (show 0≤k-1 by omega)]
  have k3 : 0≤k^3 := by positivity
  have ak : 1≤|a| := by have := abs_pos.mpr ha; omega
  have main : k^3≤|a*k^3| := by
    rw [abs_mul,abs_of_nonneg k3]
    simpa using mul_le_mul_of_nonneg_right ak k3
  have t₂ : |b*k^2|≤N*k^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul_of_nonneg_right nb (sq_nonneg k)
  have t₁ : |c*k|≤N*k^2 := by
    rw [abs_mul,abs_of_nonneg (by omega : 0≤k)]
    exact (mul_le_mul_of_nonneg_right nc (by omega)).trans (mul_le_mul_of_nonneg_left k2 np.le)
  have t₀ : |d|≤N*k^2 := nd.trans (by nlinarith [mul_le_mul_of_nonneg_left (show 1≤k^2 by omega) np.le])
  have err : |b*k^2+c*k+d|≤3*N*k^2 := by
    linarith [abs_add_le (b*k^2) (c*k), abs_add_le (b*k^2+c*k) d]
  have sub : a*k^3=form a b c d k 1-(b*k^2+c*k+d) := by dsimp [form]; ring
  rw [sub] at main
  have tri := abs_sub (form a b c d k 1) (b*k^2+c*k+d)
  have small := mul_le_mul_of_nonneg_right large (sq_nonneg k)
  nlinarith only [main,tri,err,small]

theorem cluster {h : ℕ} (F : Fin h → Cubic) {a b : ℤ} (ha : a≠0)
    (first : ∀ i, F i 0=a) (second : ∀ i, F i 1=b) :
    ∃ C N : ℤ, 0<C ∧ 0<N ∧ ∀ k : ℤ, N≤k →
      (∀ i, k^3≤2*|evaluate (F i) k 1|) ∧
      ∀ i j, (abs (|evaluate (F i) k 1|-|evaluate (F j) k 1|))^3≤C*|evaluate (F i) k 1| := by
  classical
  let w (i : Fin h) := |F i 2|+|F i 3|
  let T := |b|+1+∑ i, w i
  have wp (i : Fin h) : 0≤w i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have sumpos := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => wp i)
  have tp : 0<T := by dsimp [T]; linarith [abs_nonneg b]
  have nb : |b|≤T := by dsimp [T]; omega
  have nc (i : Fin h) : |F i 2|≤T ∧ |F i 3|≤T := by
    have h := Finset.single_le_sum (f:=w) (fun j _ => wp j) (Finset.mem_univ i)
    dsimp [w] at h
    dsimp [T]
    constructor <;> linarith [abs_nonneg (F i 2),abs_nonneg (F i 3),abs_nonneg b]
  refine ⟨2*(4*T)^3,6*T,by positivity,by positivity,?_⟩
  intro k large
  have kp : 1≤k := by omega
  have siz (i : Fin h) : k^3≤2*|evaluate (F i) k 1| := by
    unfold evaluate
    rw [first,second]
    exact bounds ha nb (nc i).1 (nc i).2 tp large
  refine ⟨siz,?_⟩
  intro i j
  let Fi := evaluate (F i) k 1
  let Fj := evaluate (F j) k 1
  have dif : Fi-Fj=(F i 2-F j 2)*k+(F i 3-F j 3) := by
    dsimp only [Fi,Fj,evaluate,form]
    rw [first,first,second,second]
    ring
  have c : |F i 2-F j 2|≤2*T := by linarith [(nc i).1,(nc j).1,abs_sub (F i 2) (F j 2)]
  have d : |F i 3-F j 3|≤2*T := by linarith [(nc i).2,(nc j).2,abs_sub (F i 3) (F j 3)]
  have diffbound : |Fi-Fj|≤4*T*k := by
    rw [dif]
    have tri := abs_add_le ((F i 2-F j 2)*k) (F i 3-F j 3)
    rw [abs_mul,abs_of_nonneg (by omega : 0≤k)] at tri
    nlinarith [mul_le_mul_of_nonneg_right c (by omega : 0≤k),mul_le_mul_of_nonneg_left kp tp.le]
  have both : abs (|Fi|-|Fj|)≤|Fi-Fj| := abs_abs_sub_abs_le_abs_sub ..
  have power := pow_le_pow_left₀ (abs_nonneg _) (both.trans diffbound) 3
  change (abs (|Fi|-|Fj|))^3≤2*(4*T)^3*|Fi|
  calc
    _≤(4*T*k)^3 := power
    _=(4*T)^3*k^3 := mul_pow ..
    _≤(4*T)^3*(2*|Fi|) := mul_le_mul_of_nonneg_left (siz i) (by positivity)
    _=_ := by ring

#print axioms cluster
end ThreeCubesResearch.CubicClusterSize
