import Dec26GUFlexSizes

/-! Translate linear form bounds into quarter-cube gap estimates. -/
namespace ThreeCubesResearch.GUFlex.Moving

structure Band (M x y z G H s m : ℤ) : Prop where
  rep : ∃ X Y Z : ℤ, X ≡ x [ZMOD M] ∧ Y ≡ y [ZMOD M] ∧
    Z ≡ z [ZMOD M] ∧ Y+Z=s ∧ X^3+Y^3+Z^3=m
  large : H<s
  pos : 0 < m
  lowerBound : s<G* |4*m-s^3|
  upperBound : |4*m-s^3| < G*s

def width (A C q : ℤ) := 3* |q| * A^2*C^2

variable {A C q v H s k P₀ E : ℤ}

theorem width_pos (ha : A≠0) (hc : 0<C) (hq : q<0) :
    0<width A C q := by
  have nq := abs_pos.mpr hq.ne
  unfold width
  positivity

private theorem gap (ha : A≠0) (hc : 0<C) (hq : q<0) (hp : 0<P₀)
    (hs : Size C v (P₀*A^2*s)) (hk : Size C v |k|) (eq : P₀*E=3*k*q) :
    s<width A C q* |E| ∧ |E| < width A C q*s := by
  have hn := abs_pos.mpr hq.ne
  have ae : P₀* |E| = 3* |q| * |k| := by
    rw [←abs_of_pos hp,←abs_mul,eq,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<3 by decide)]
    ring
  have a1 : 1≤A^2 := by have : 0<A^2 := (by positivity);omega
  have b1 : 1≤3* |q| := by omega
  have pp : 0<s := pos_of_mul_pos_right hs.pos (by positivity)
  unfold width
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    calc
      P₀*s ≤ P₀*A^2*s := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hp.le a1) pp.le
      _ < C^2* |k| := hs.compare hk hc
      _ ≤ C^2*(P₀* |E|) := by
        rw [ae]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) b1) (sq_nonneg _)
      _ ≤ 3* |q| * A^2*(C^2*(P₀* |E|)) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le b1 a1)
      _ = P₀*(3* |q| * A^2*C^2* |E|) := by ring
  · apply lt_of_mul_lt_mul_left _ hp.le
    calc
      P₀* |E| = 3* |q| * |k| := ae
      _ < 3* |q| * (C^2*(P₀*A^2*s)) := mul_lt_mul_of_pos_left (hk.compare hs hc) (by positivity)
      _ = P₀*(3* |q| * A^2*C^2*s) := by ring

variable {a M x y z X W : ℤ}

theorem Start.axis (p : Start a A M x y z s X W) : S a X W=P a*A^2*s := by
  unfold S
  linear_combination -p.line

theorem shell (p : Start a A M x y z s X W) (hn : A≠0) (hc : 0<C)
    (ha : a≤ -4) (hq : q<0) (eq : V a X W=q)
    (hs : Size C v (S a X W)) (hk : Size C v |K a X W|)
    (hh : 0≤H) (hv : C*(P a*A^2*(H+width A C q)) < v) :
    ∃ m : ℤ, Band M x y z (width A C q) H s m ∧
      P a*(4*m-s^3)=3*K a X W*q := by
  obtain ⟨Y,Z,ex,ey,ez,es,_,e⟩ := p.extract
  rw [eq] at e
  rw [p.axis] at hs
  have hp := (coeff_pos ha).1
  have pw := width_pos hn hc hq
  have big : H+width A C q<s := by
    have h := lt_of_mul_lt_mul_left (hv.trans hs.big) hc.le
    exact lt_of_mul_lt_mul_left h (by positivity)
  obtain ⟨lo,hi⟩ := gap hn hc hq hp hs hk e
  refine ⟨_,⟨⟨X,Y,Z,ex,ey,ez,es,rfl⟩,by omega,?_,lo,hi⟩,e⟩
  have ps : 0<s := by omega
  have ls : width A C q<s^2 := by nlinarith only [hh,big,mul_nonneg ps.le (show 0 ≤ s-1 by omega)]
  linarith only [mul_lt_mul_of_pos_right ls ps,hi,neg_le_abs (4*(X^3+Y^3+Z^3)-s^3)]

#print axioms shell
end ThreeCubesResearch.GUFlex.Moving
