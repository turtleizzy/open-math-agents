import QuadraticNormTraces

/-! A square obstruction and a quantified bound independent of the orientation of the norm cofactor. -/

namespace ThreeCubesResearch.QuadraticAllTraces

def offset (m T : ℤ) := T^4-8*m*T
def constantTerm (m T M : ℤ) := (offset m T)^3+64*m*M^3-16*M^6
def approximation (m T u : ℤ) := 6*u^3+3*(offset m T)*u
def residue (m M : ℤ) := 648*m^3*M-243*m^4

/-- This identity uses only the trace and norm of a purported integral pair. -/
theorem square_gap (m T u Z M b : ℤ)
    (chart : 4*M*Z=offset m T+3*u^2)
    (trace : M*(M^2+3*b^2)=4*(Z^3+m)) :
    3*((8*M^2*b)^2-(approximation m T u)^2)=
      9*(offset m T)^2*u^2+4*constantTerm m T M := by
  have chart3 := congrArg (fun a : ℤ => a^3) chart
  change (4*M*Z)^3=(offset m T+3*u^2)^3 at chart3
  unfold approximation constantTerm
  linear_combination 64*M^3*trace + 4*chart3

/-- The gap's square lies in one explicit residue class modulo the squared seed divisor. -/
theorem gap_residue (m T u v M b : ℤ) (hM : M=T^3+m)
    (hu : u^2=T*(T^3+4*m)+8*M^2*v) :
    M^2∣(8*M^2*b-approximation m T u)^2-residue m M := by
  have ap : approximation m T u=9*T^4*u+48*M^2*u*v := by
    unfold approximation offset
    linear_combination 6*u*hu
  rw [ap]
  let f := 8*b-48*u*v
  refine ⟨M^2*f^2-18*T^4*u*f+648*T^8*v+81*(M^2-6*m^2),?_⟩
  dsimp [f,residue]
  rw [hM] at hu ⊢
  linear_combination 81*T^8*hu

/-- Excluding the fixed elliptic curve gives a gap at least half the seed, in a squared form. -/
theorem gap_lower (m M d : ℤ) (Mpos : 0<M)
    (small : 4*|residue m M|≤M^2)
    (cong : M^2∣d^2-residue m M) (exception : d^2≠residue m M) :
    M^2≤4*d^2 := by
  obtain ⟨k,hk⟩ := cong
  have kn : k≠0 := by intro z; rw [z,mul_zero] at hk; omega
  have pos : 0<k := by
    by_contra! neg
    have K : k≤ -1 := by omega
    have hp : 0≤M^2*(-1-k) := mul_nonneg (sq_nonneg _) (by omega)
    have ub := le_abs_self (residue m M)
    nlinarith [sq_nonneg d,sq_pos_of_pos Mpos]
  have hp : 0≤M^2*(k-1) := mul_nonneg (sq_nonneg _) (by omega)
  have lb := neg_abs_le (residue m M)
  nlinarith

/-- Effective upper bound on the chart parameter, allowing every representation
of the fixed cofactor. The positive gap can be bounded using its residue. -/
theorem parameter_bound (m T u Z M b : ℤ) (u0 : 0≤u) (b0 : 0≤b)
    (c0 : 0≤offset m T) (chart : 4*M*Z=offset m T+3*u^2)
    (trace : M*(M^2+3*b^2)=4*(Z^3+m)) :
    let d:=|8*M^2*b-approximation m T u|
    d*u≤(offset m T)^2 ∨ 9*d*u^3≤4*|constantTerm m T M| := by
  let A:=approximation m T u
  let W:=8*M^2*b
  let d:=|W-A|
  change d*u≤(offset m T)^2 ∨ 9*d*u^3≤4*|constantTerm m T M|
  have A0 : 0≤A := by unfold A approximation;positivity
  have W0 : 0≤W := by unfold W;positivity
  have e := square_gap m T u Z M b chart trace
  change 3*(W^2-A^2)=_ at e
  have absEq : |3*(W^2-A^2)|=3*d*(W+A) := by
    rw [show W^2-A^2=(W-A)*(W+A) by ring,abs_mul,abs_mul,abs_of_nonneg (add_nonneg W0 A0)]
    norm_num [d];ring
  have bnd : 3*d*(W+A) ≤ 9*(offset m T)^2*u^2+4*|constantTerm m T M| := by
    rw [←absEq,e]
    calc
      _ ≤ |9*(offset m T)^2*u^2|+|4*constantTerm m T M| := abs_add_le ..
      _ = _ := by rw [abs_of_nonneg (by positivity : 0≤9*(offset m T)^2*u^2),abs_mul];norm_num
  have big : 6*u^3≤W+A := by
    unfold A approximation
    nlinarith [mul_nonneg c0 u0]
  have DB := mul_le_mul_of_nonneg_left big (show 0≤3*d by dsimp [d];positivity)
  by_cases h : d*u≤(offset m T)^2
  · exact Or.inl h
  · right
    have extra := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) (sq_nonneg u)
    nlinarith

#print axioms square_gap
#print axioms gap_residue
#print axioms gap_lower
#print axioms parameter_bound

end ThreeCubesResearch.QuadraticAllTraces
