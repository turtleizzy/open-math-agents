import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A small real perturbation gives an exact integer triple when the neighboring
levels in the same modulus class have been excluded. -/
namespace ThreeCubesResearch.AngularRootTransfer

def fiber {R : Type*} [CommRing R] (d z x : R) := x^3+(d-x)^3+z^3

theorem translated {R : Type*} [CommRing R] (d z t e : R) :
    fiber d z (t+e)-fiber d z t=3*d*e*(2*t-d+e) := by
  dsimp [fiber]; ring

theorem discriminant {R : Type*} [CommRing R] (z x n j : R)
    (h : fiber 1 z x=n+j) : (6*x-3)^2=12*(n-z^3)-3+12*j := by
  dsimp [fiber] at h
  linear_combination 12*h

theorem excluded {R : Type*} [CommRing R] (z n j : R)
    (ns : ¬∃ m : R, m^2=12*(n-z^3)-3+12*j) :
    ∀ x : R, fiber 1 z x≠n+j := by
  intro x h
  exact ns ⟨6*x-3,discriminant z x n j h⟩

theorem divisible (d z x n : ℤ) (hr : d∣z^3-n) :
    d∣fiber d z x-n := by
  rcases hr with ⟨r,hr⟩
  refine ⟨3*x^2-3*d*x+d^2+r, ?_⟩
  dsimp [fiber]; linear_combination hr

theorem snap (d z x n k : ℤ) (hd : 0<d) (hr : d∣z^3-n)
    (avoid : ∀ j : ℤ, j≠0 → |j|≤k → fiber d z x≠n+j*d)
    (small : |fiber d z x-n|<(k+1)*d) : fiber d z x=n := by
  obtain ⟨j,hj⟩:=divisible d z x n hr
  rw [hj,abs_mul,abs_of_pos hd,mul_comm d] at small
  have jk : |j|≤k := by
    have := (mul_lt_mul_iff_left₀ hd).mp small
    omega
  by_cases z : j=0
  · simp [z] at hj; omega
  · exact False.elim (avoid j z jk (by linarith [mul_comm d j]))

theorem real_window (d z t e k : ℝ)
    (hd : 1≤d) (hk : 0<k) (hkd : k≤d)
    (hz : fiber d z t=0) (slope : |2*t-d|≤6*d)
    (near : d*|e|≤k/40) :
    |fiber d z (t+e)|<k*d := by
  have hd0 : 0≤d := by linarith
  have he1 : |e|≤1 := by
    by_contra! hj
    have hprod := mul_lt_mul_of_pos_left hj (show 0<d by linarith)
    linarith
  have hp : |2*t-d+e|≤7*d :=
    le_trans (abs_add_le _ _) (by linarith)
  have eq := translated d z t e
  rw [hz, sub_zero] at eq
  rw [eq,abs_mul,abs_mul,abs_mul,abs_of_nonneg hd0]
  norm_num
  calc
    3*d*|e| * |2*t-d+e| ≤ (3*d*|e|)*(7*d) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (3*(d*|e|))*(7*d) := by ring
    _ ≤ (3*(k/40))*(7*d) := by gcongr
    _ < k*d := by nlinarith [mul_pos hk (show 0<d by linarith)]

theorem controlled_integer_hit (d z x n k : ℤ) (hd : 0<d) (hk : 0<k)
    (hkd : k≤d) (hn : |n|≤d) (hr : d∣z^3-n)
    (avoid : ∀ j : ℤ, j≠0 → |j|≤k → fiber d z x≠n+j*d)
    (t : ℝ) (hz : fiber (d:ℝ) z t=0) (slope : |2*t-d|≤6*d)
    (near : (d:ℝ)*|(x:ℝ)-t|≤(k:ℝ)/40) :
    x^3+(d-x)^3+z^3=n := by
  have hwin := real_window d z t ((x:ℝ)-t) k
    (by exact_mod_cast (show (1:ℤ)≤d by omega)) (by exact_mod_cast hk)
    (by exact_mod_cast hkd) hz slope near
  rw [add_sub_cancel] at hwin
  have hw : |fiber d z x|<k*d := by
    dsimp [fiber] at hwin ⊢
    exact_mod_cast hwin
  apply snap d z x n k hd hr avoid
  calc
    |fiber d z x-n| ≤ |fiber d z x| + |n| := abs_sub _ _
    _ < k*d + d := add_lt_add_of_lt_of_le hw hn
    _ = (k+1)*d := by ring

theorem interior_slope (d z t : ℝ) (hd : 0<d)
    (hl : -3*d≤z) (ht : fiber d z t=0) : |2*t-d|≤6*d := by
  have eq : 3*d*(2*t-d)^2= -4*z^3-d^3 := by
    dsimp [fiber] at ht; linear_combination 4*ht
  have cube := (Odd.strictMono_pow (show Odd 3 by decide)).monotone hl
  have hs : (2*t-d)^2 ≤ (6*d)^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<3*d)).mp
    nlinarith [mul_pos hd (sq_pos_of_pos hd)]
  exact (abs_le).mpr ⟨by nlinarith [sq_nonneg (2*t-d+6*d)],by nlinarith [sq_nonneg (2*t-d-6*d)]⟩

theorem sine_window (H t v : ℝ) (hH : 0<H) (ht : |t|≤1/2)
    (h : 0 < (1-H^2/4*(Real.sin (Real.pi*t))^2)*v^2) :
    H*|t|<1 := by
  have eq : (Real.sin (Real.pi*|t|))^2=(Real.sin (Real.pi*t))^2 := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mul_neg, Real.sin_neg, neg_sq]
  have hcoef : 0<1-H^2/4*(Real.sin (Real.pi*t))^2 := by
    by_contra! hc
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg v))) h
  have hs := Real.le_sin_mul (x:=2*|t|) (by positivity) (by linarith)
  rw [show Real.pi / 2 * (2*|t|) = Real.pi*|t| by ring] at hs
  have hbound : (H*Real.sin (Real.pi*|t|))^2<4 := by
    rw [mul_pow,eq]
    nlinarith
  have ht' : H*Real.sin (Real.pi*|t|)<2 := by
    nlinarith [sq_nonneg (H*Real.sin (Real.pi*|t|)-2)]
  linarith [mul_le_mul_of_nonneg_left hs hH.le]

/-- The zero and neighboring coefficients of the square of the triangular
Fourier polynomial, before its common factor of the inverse fourth power. -/
def energy (H : ℕ) : ℚ := (H:ℚ)^2+2*∑ j ∈ Finset.range H, (j:ℚ)^2
def adjacent (H : ℕ) : ℚ := 2*∑ j ∈ Finset.range H, (j:ℚ)*((j:ℚ)+1)

theorem energy_values (H : ℕ) :
    3*energy H=2*(H:ℚ)^3+H ∧ energy H-adjacent H=H := by
  induction H with
  | zero => norm_num [energy,adjacent]
  | succ H ih =>
    rcases ih with ⟨ea,eb⟩
    dsimp [energy,adjacent] at ea eb ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    exact ⟨by linear_combination ea, by linear_combination eb⟩

theorem constant_mode (H : ℕ) (hh : H≠0) :
    (energy H-(H:ℚ)^2/8*(energy H-adjacent H))/(H:ℚ)^4 =
      13/(24*(H:ℚ))+1/(3*(H:ℚ)^3) := by
  have hn : (H:ℚ)≠0 := by exact_mod_cast hh
  obtain ⟨ea,eb⟩:=energy_values H
  rw [eb]
  field_simp
  linear_combination 192*ea

def advance {R : Type*} [CommRing R] (p : R×R) : R×R :=
  (49*p.1+24*p.2,100*p.1+49*p.2)

def pell (j : ℕ) : ℤ×ℤ := advance^[j] (1,2)

theorem pell_identity {R : Type*} [CommRing R] (t u : R) :
    25*(advance (t,u)).1^2-6*(advance (t,u)).2^2=25*t^2-6*u^2 := by
  dsimp [advance]; ring

theorem pell_square (j : ℕ) : 25*(pell j).1^2-6*(pell j).2^2=1 := by
  induction j with
  | zero => norm_num [pell]
  | succ j ih =>
    change 25*(advance^[j+1] ((1,2):ℤ×ℤ)).1^2-6*(advance^[j+1] ((1,2):ℤ×ℤ)).2^2=1
    rw [Function.iterate_succ_apply']
    exact (pell_identity (pell j).1 (pell j).2).trans ih

theorem pell_witness (t u : ℤ) (h : 25*t^2-6*u^2=1) :
    (-t-u)^3+(-t+u)^3+(3*t)^3=t := by linear_combination t*h

theorem every_pell (j : ℕ) :
    let t:=(pell j).1
    let u:=(pell j).2
    (-t-u)^3+(-t+u)^3+(3*t)^3=t :=
  pell_witness _ _ (pell_square j)

theorem pell_period_thirteen (x y : ZMod 13) : advance^[7] (x,y)=(x,y) := by
  change advance (advance (advance (advance (advance (advance (advance (x,y)))))))=(x,y)
  have a : (43374646022449 : ZMod 13)=1 := by decide +kernel
  have b : (21249150105768 : ZMod 13)=0 := by decide +kernel
  have c : (88538125440700 : ZMod 13)=0 := by decide +kernel
  apply Prod.ext <;> dsimp [advance] <;> ring_nf <;> simp [a,b,c]

theorem pell_noncube_mod : ∀ z : ZMod 13, z^3≠(97:ZMod 13) := by decide

theorem checked_control :
    fiber (1811:ℤ) (-5100) 5819 = -253 ∧
    (333:ℤ)^3 % 1811 = (-253:ℤ)%1811 ∧
    let d : ℤ := 1811
    let H := 40*d
    let m := 6*5819-3*d
    (H*m-3)^2*d < H^2*(-12*(-5100)^3-3*d^3) ∧
    H^2*(-12*(-5100)^3-3*d^3)<(H*m+3)^2*d := by
  dsimp [fiber]; decide +kernel

#print axioms translated
#print axioms discriminant
#print axioms excluded
#print axioms divisible
#print axioms snap
#print axioms real_window
#print axioms controlled_integer_hit
#print axioms interior_slope
#print axioms sine_window
#print axioms energy_values
#print axioms constant_mode
#print axioms pell_identity
#print axioms pell_square
#print axioms pell_witness
#print axioms every_pell
#print axioms pell_period_thirteen
#print axioms pell_noncube_mod
#print axioms checked_control
end ThreeCubesResearch.AngularRootTransfer
