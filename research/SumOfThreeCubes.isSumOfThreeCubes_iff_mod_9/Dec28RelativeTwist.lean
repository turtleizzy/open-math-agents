import Dec28RelativeGuard

/-! A universal local factor with fixed coordinate sum two, and descent through the scale. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra

variable {n k C D e v L : ℤ} {U : Vec ℤ}

def twist (n v : ℤ) : Eis := ⟨1+3*n*v^3,1-3*n*v^3⟩
def normSix (n v : ℤ) := 1+27*n^2*v^6

theorem twist_norm (n v : ℤ) : (twist n v).norm=normSix n v := by
  rw [norm_formula]
  unfold twist normSix
  ring

theorem twist_sum (n v : ℤ) : (twist n v).re+(twist n v).im=2 := by
  unfold twist
  ring

theorem twist_local (h : IsCoprime (normSix n v) (guardValue n C D)) :
    Local n C D 1 (twist n v) := by
  let j := 9*n*v^3
  have pj : IsCoprime (normSix n v) j :=
    ⟨1,-3*n*v^3,by unfold normSix j;ring⟩
  unfold guardValue at h
  constructor
  · rw [twist_norm]
    unfold normSix
    positivity
  · rw [twist_norm,mul_one]
    exact h.of_mul_right_right
  · rw [twist_norm]
    exact ⟨-3*n*v^2,n,by unfold normSix;ring⟩
  rw [twist_norm]
  exact ⟨j,Int.modEq_iff_dvd.mpr ⟨-3,by unfold normSix j;ring⟩,
    pj.mul_right h.of_mul_right_left⟩

theorem Frame.window {T : Eis} (f : Frame n k C D e)
    (hi : L*(rawC n k)^2 < (rawD n k)^2*T.norm)
    (hw : Near L ((rawD n k)^3*T.norm*(T.re+T.im)) ((rawC n k)^3)) :
    Window L C D T := by
  have p := f.pos
  unfold rawC rawD at hi hw
  rw [←f.c,←f.d,mul_pow,mul_pow,mul_left_comm, mul_assoc] at hi
  rw [←f.c,←f.d,mul_pow,mul_pow,mul_assoc (e^3),mul_assoc (e^3)] at hw
  exact ⟨f.bounds.1,lt_of_mul_lt_mul_left hi (by positivity),hw.unscale (by positivity)⟩

theorem Framed.approximate (h : Framed n k)
    (cp : IsCoprime (normSix n v) (rawGuard n k))
    (hi : L*(rawC n k)^2 < (rawD n k)^2*normSix n v)
    (hw : Near L ((rawD n k)^3*normSix n v*2) ((rawC n k)^3)) (B : ℤ) :
    Approximate n L B := by
  obtain ⟨C,D,e,U,f,u⟩ := h
  rw [f.guard_eq] at cp
  exact realize_window (u.local_family (twist_local cp.of_mul_right_right))
    (f.window (by rwa [twist_norm]) (by rwa [twist_norm,twist_sum])) B

#print axioms Framed.approximate

end ThreeCubesResearch.CubicBalance
