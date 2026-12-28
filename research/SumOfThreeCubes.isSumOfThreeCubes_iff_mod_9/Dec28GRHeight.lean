import Dec28GRAffine
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
Outside a box of side O(√|n|) some coordinate pair gives a nonsquare
positive Pell discriminant exceeding 4n². The square case uses Fermat at three.
-/

namespace ThreeCubesResearch.GRReduce
open SumOfThreeCubes

variable {x y z n H : ℤ}

def Small (n : ℤ) : Prop :=
  ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ x^2≤16*|n| ∧ y^2≤16*|n| ∧ z^2≤16*|n|

def disc (x y z : ℤ) := -3*(x+y)*(4*z^3+(x+y)^3)

def Far (n : ℤ) : Prop :=
  ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ 4*n^2<disc x y z

private theorem beside (hp : 0<H) (h : 3*H^2≤4*x^2) :
    (5*H)^3≤(6*|x|)^3 := by
  apply pow_le_pow_left₀ (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [mul_pow,mul_pow,sq_abs]
  nlinarith only [h,sq_nonneg H]

private theorem crowded (hp : 0<H) (hb : 16*|n|<H^2)
    (e : n=x^3+y^3+z^3)
    (hx : 3*H^2≤4*x^2) (hy : 3*H^2≤4*y^2) (hz : |z|≤H)
    (same : (0≤x ∧ 0≤y) ∨ (x≤0 ∧ y≤0)) : False := by
  have hh : |x|^3+|y|^3=|x^3+y^3| := by
    rcases same with h|h
    · rw [abs_of_nonneg h.1,abs_of_nonneg h.2,abs_of_nonneg]
      have := h.1;have := h.2
      positivity
    · have hn : x^3+y^3≤0 := by
        have := neg_nonneg.mpr h.1
        have := neg_nonneg.mpr h.2
        have hv : 0≤(-x)^3+(-y)^3 := by positivity
        linarith
      rw [abs_of_nonpos h.1,abs_of_nonpos h.2,abs_of_nonpos hn]
      ring
  have hxy := abs_sub n (z^3)
  rw [show n-z^3=x^3+y^3 by linear_combination e,←hh,abs_pow] at hxy
  have hH : H^2≤H^3 := by
    rw [pow_succ H 2]
    exact le_mul_of_one_le_right (sq_nonneg H) hp
  linarith only [beside hp hx,beside hp hy,pow_le_pow_left₀ (abs_nonneg z) hz 3,hxy,hH,hb,
    sq_nonneg H]

private theorem gap (hn : n≠0) (eq : n=x^3+y^3+z^3)
    (hb : 16*|n|<x^2) (hy : |y|≤|x|) (hd : x^2<4*(x^2-y^2)) :
    4*n^2<disc x y z := by
  have h₀ := abs_pos.mpr hn
  have h₄ : 4≤|x| := by
    nlinarith only [h₀,hb,sq_abs x,abs_nonneg x]
  have h₁ : 4*|n|+24*|x|<9*x^2 := by
    nlinarith only [h₄,hb,sq_abs x]
  have h₂ := mul_lt_mul_of_pos_left h₁ h₀
  have h₃ := mul_lt_mul_of_pos_right hb (show 0<9*x^2 by nlinarith)
  have h₅ := pow_le_pow_left₀ (sq_nonneg x) hd.le 2
  have h₆ : n*(x+y)≤2*|n| * |x| := by
    calc
      _ ≤ |n*(x+y)| := le_abs_self _
      _ = |n| * |x+y| := abs_mul _ _
      _ ≤ |n| * (2*|x|) := mul_le_mul_of_nonneg_left
        (by linarith only [abs_add_le x y,hy]) h₀.le
      _ = _ := by ring
  have h₇ : disc x y z=9*(x^2-y^2)^2-12*n*(x+y) := by
    unfold disc
    linear_combination 12*(x+y)*eq
  rw [h₇]
  linarith only [h₂,h₃,h₅,h₆,sq_abs n]

private theorem far (hn : n≠0) (eq : n=x^3+y^3+z^3)
    (hb : 16*|n|<x^2) (hy : |y|≤|x|) (hz : |z|≤|x|) : Far n := by
  by_cases hy' : x^2<4*(x^2-y^2)
  · exact ⟨x,y,z,eq,gap hn eq hb hy hy'⟩
  by_cases hz' : x^2<4*(x^2-z^2)
  · have eq' : n=x^3+z^3+y^3 := by linear_combination eq
    exact ⟨x,z,y,eq',gap hn eq' hb hz hz'⟩
  have hp : 0< |x| := abs_pos.mpr (by intro h;rw [h] at hb;norm_num at hb;linarith [abs_nonneg n])
  have hb' : 16*|n|< |x|^2 := by rwa [sq_abs]
  have h₁ : 3*|x|^2≤4*x^2 := by rw [sq_abs];nlinarith
  have h₂ : 3*|x|^2≤4*y^2 := by rw [sq_abs];omega
  have h₃ : 3*|x|^2≤4*z^2 := by rw [sq_abs];omega
  exfalso
  have hxy : ¬((0≤x ∧ 0≤y) ∨ (x≤0 ∧ y≤0)) := crowded hp hb' eq h₁ h₂ hz
  have hxz : ¬((0≤x ∧ 0≤z) ∨ (x≤0 ∧ z≤0)) :=
    crowded hp hb' (by linear_combination eq) h₁ h₃ hy
  exact crowded hp hb' (by linear_combination eq) h₂ h₃ (le_refl _) (by omega)

theorem small_or_far (hn : n≠0) (h : IsSumOfThreeCubes n) : Small n ∨ Far n := by
  obtain ⟨x,y,z,e⟩ := h
  by_cases hs : x^2≤16*|n| ∧ y^2≤16*|n| ∧ z^2≤16*|n|
  · exact Or.inl ⟨x,y,z,e,hs⟩
  right
  have sq {a b : ℤ} (h : |a|≤|b|) : a^2≤b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2
  rcases le_total |x| |y| with hxy|hyx
  · rcases le_total |y| |z| with hyz|hzy
    · have := sq hxy;have := sq hyz
      exact far hn (by linear_combination e) (by omega) (hxy.trans hyz) hyz
    · have := sq hxy;have := sq hzy
      exact far hn (by linear_combination e) (by omega) hxy hzy
  · rcases le_total |x| |z| with hxz|hzx
    · have := sq hyx;have := sq hxz
      exact far hn (by linear_combination e) (by omega) hxz (hyx.trans hxz)
    · have := sq hyx;have := sq hzx
      exact far hn e (by omega) hyx hzx

private theorem square_zero {s k : ℤ} (hs : s≠0)
    (hk : -3*s*(4*z^3+s^3)=k^2) : s+z=0 := by
  have he : (3*s^2+k)^3+(3*s^2-k)^3+(6*s*z)^3=0 := by
    linear_combination -18*s^2*hk
  have e : (3*(s:ℚ)^2+k)^3+(3*(s:ℚ)^2-k)^3+(6*(s:ℚ)*z)^3=0 := by exact_mod_cast he
  have h : (6:ℚ)*s*(s+z)=0 := by
    rcases GRConic.cyclic e with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;> linear_combination p+q
  exact (mul_eq_zero.mp (show (6:ℤ)*s*(s+z)=0 by exact_mod_cast h)).resolve_left
    (mul_ne_zero (by decide) hs)

theorem nonsquare (hn : n≠0) (eq : n=x^3+y^3+z^3)
    (h : 4*n^2<disc x y z) : ¬IsSquare (disc x y z) := by
  rintro ⟨k,hk⟩
  have hs : x+y≠0 := by
    intro he
    unfold disc at h
    rw [he] at h
    nlinarith
  have hw := square_zero (k:=k) (z:=z) hs (by rw [sq];exact hk)
  have he : n=3*x*y*z := by
    linear_combination eq+(x^2+y^2+z^2-x*y-y*z-z*x)*hw
  have hx : x≠0 := by intro h;rw [h] at he;apply hn;linear_combination he
  have hy : y≠0 := by intro h;rw [h] at he;apply hn;linear_combination he
  have h₁ : |x+y|≤2*|x| * |y| := by
    have h₀ := abs_add_le x y
    nlinarith only [h₀,abs_pos.mpr hx,abs_pos.mpr hy]
  have hz : z= -(x+y) := by omega
  have h₂ : z^2≤(2*|x| * |y|)^2 := by
    rw [hz,←sq_abs (-(x+y)),abs_neg]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)
  have h₄ : disc x y z=9*z^4 := by unfold disc;rw [hz];ring
  rw [he,h₄] at h
  linarith only [h₃,h]

#print axioms small_or_far
#print axioms nonsquare

end ThreeCubesResearch.GRReduce
