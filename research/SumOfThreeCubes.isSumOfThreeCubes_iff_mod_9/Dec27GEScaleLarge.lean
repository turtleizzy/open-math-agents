import Dec27GEScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! The trace is arbitrarily large and the forced square has root of order
at least the nine-tenths power of its absolute value. -/

namespace ThreeCubesResearch.Dec27GE.Scale

variable {n v m j w r H : ℤ}

theorem p_large (h : 1≤v) : v^2≤P v ∧ v≤P v := by
  unfold P
  constructor <;> nlinarith

theorem p_small (h : 1≤v) : P v≤(27*v-1)^2 := by
  unfold P
  nlinarith

theorem g_bounds (h : 1≤v) : 1≤G v ∧ G v≤147*(1728*v)*P (1728*v) := by
  have t : 1≤1728*v := by omega
  have p := (p_large t).2
  have k : 1≤K v := by unfold K; omega
  have kp : 1≤K v*P (1728*v) := one_le_mul_of_one_le_of_one_le k (by omega)
  have tp : 1≤1728*v*P (1728*v) := one_le_mul_of_one_le_of_one_le t (by omega)
  unfold G K at *
  constructor <;> nlinarith

theorem w_bound (h : 1≤v) : v*G v^3≤147^3*P (1728*v)^5 := by
  have t : 1≤1728*v := by omega
  have p := p_large t
  have p0 : 0≤P (1728*v) := by linarith [p.2]
  have g := g_bounds h
  have g0 : 0≤G v := by linarith [g.1]
  calc
    _ ≤ (1728*v)*(147*(1728*v)*P (1728*v))^3 := by
      gcongr
      · omega
      · exact g.2
    _ = 147^3*((1728*v)^2)^2*P (1728*v)^3 := by ring
    _ ≤ 147^3*(P (1728*v))^2*P (1728*v)^3 := by
      gcongr
      exact p.1
    _ = _ := by ring

theorem nine_tenths (hv : 1≤v) (hj : 1≤j) (hw : 1≤w) (e : w=n^2*j^3)
    (e' : w=v*G v^3) :
    |n*j*(4-27*w)|^9≤27^9*147^6*|n|^3*((27*w-1)*P (1728*v))^10 := by
  have p0 : 0≤P (1728*v) := by linarith [(p_large (show 1≤1728*v by omega)).2]
  have ub : w≤147^3*P (1728*v)^5 := by rw [e'];exact w_bound hv
  have nw : |n|^2*j^3=w := by rw [sq_abs,e]
  rw [abs_mul,abs_mul,abs_of_pos (by omega : 0<j),
    abs_of_neg (by omega : 4-27*w<0)]
  have aux : 0≤|n| *j * -(4-27*w) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (by omega)) (by omega)
  calc
    _ ≤ (|n| *j*(27*w))^9 := by gcongr; omega
    _ = 27^9*|n|^3*(|n|^2*j^3)^3*w^9 := by ring
    _ = 27^9*|n|^3*w^10*w^2 := by rw [nw]; ring
    _ ≤ 27^9*|n|^3*w^10*(147^3*P (1728*v)^5)^2 := by gcongr
    _ = 27^9*147^6*|n|^3*(w*P (1728*v))^10 := by ring
    _ ≤ _ := by gcongr; omega

theorem ratio (hv : 1≤v) (hw : 1≤w) (e' : w=v*G v^3)
    (hr : n*S v=3*r) (h : H*|n|<v) :
    H*|r|<((27*w-1)*P (1728*v))^2 := by
  have hp := (p_large (show 1≤1728*v by omega)).2
  have p : 1≤P (1728*v) := by omega
  have eq : P w=P (1728*v)^2*S v := by rw [e',second]
  have s : 0<S v := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (P (1728*v))) bad,(p_large hw).2]
  have h' : H*|n|<P (1728*v)^4 := by
    have a : P (1728*v)≤P (1728*v)^2 := by nlinarith
    nlinarith
  have hr' : |n| *S v=3*|r| := by
    have := congrArg abs hr
    rw [abs_mul,abs_mul,abs_of_pos s,abs_of_pos (show (0:ℤ)<3 by decide)] at this
    exact this
  have main : 3*(H*|r|)<((27*w-1)*P (1728*v))^2 := by
    calc
      _ = H*(3*|r|) := by ring
      _ = H*|n| *S v := by rw [← hr'];ring
      _ < P (1728*v)^4*S v := mul_lt_mul_of_pos_right h' s
      _ = P w*P (1728*v)^2 := by rw [eq];ring
      _ ≤ (27*w-1)^2*P (1728*v)^2 :=
        mul_le_mul_of_nonneg_right (p_small hw) (sq_nonneg _)
      _ = _ := by ring
  linarith [sq_nonneg ((27*w-1)*P (1728*v))]

theorem large (n H : ℤ) (hn : n ≠ 0) :
    ∃ z r c : ℤ, n=z^3+3*r*c^2 ∧ |z| > H ∧ c^2>H*|r| ∧
      |z|^9≤27^9*147^6*|n|^3*c^10 ∧
      ((∃ i : ℤ, i^2=(2*z-r)^2+4*c^2 ∨ i^2=(2*z+r)^2-4*c^2) →
        ∃ x y w : ℤ, x^3+y^3+w^3=n) := by
  let m := 3*|H| +1
  let v := m^3*n^2
  let j := m*G v
  let w := n^2*j^3
  have hm : 1≤m := by unfold m;linarith [abs_nonneg H]
  have hm' : H<m := by unfold m;linarith [le_abs_self H,abs_nonneg H]
  have ha : 1≤|n| := by have := abs_pos.mpr hn; omega
  have han : |n|≤n^2 := by nlinarith [sq_abs n]
  have hm3 : m≤m^3 := by
    nlinarith [mul_nonneg (show 0≤m by omega) (show 0≤m^2-1 by nlinarith)]
  have mv : m*|n|≤v := by
    unfold v
    gcongr
  have hv : 1≤v := by nlinarith
  have hj : m≤j := by
    unfold j
    nlinarith [(g_bounds hv).1]
  have hj1 : 1≤j := by omega
  have hw : 1≤w := one_le_mul_of_one_le_of_one_le
    (show 1≤n^2 by omega) (one_le_pow₀ hj1)
  have he : w=v*G v^3 := by unfold w j v; ring
  obtain ⟨r,hr⟩ := divisible |H| n
  have sol := row (v:=v) (m:=m) (w:=w) (j:=j) (n:=n) (r:=r) rfl rfl rfl hr
  refine ⟨_,_,_,sol,?_,ratio hv hw he hr (by nlinarith),
    nine_tenths hv hj1 hw rfl he,lift sol⟩
  rw [abs_mul,abs_mul,abs_of_pos (by omega : 0<j),
    abs_of_neg (by omega : 4-27*w<0)]
  have hj' : j≤|n| *j := by nlinarith
  nlinarith

#print axioms transfer
#print axioms row
#print axioms lift
#print axioms large

end ThreeCubesResearch.Dec27GE.Scale
