import Dec28SANorm
import Dec28SACancel
import Dec28BalanceRow

/-!
Exact equations for any closed balanced row. The normalization and cancellation
of powers of k are separated from inversion of the leading coefficients.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {K : Type*}

structure Coordinates [CommRing K] (n C D r U V W s z d : K) : Prop where
  trace : (C^3+n*D^3)^2*d =
    s*realBlock n C D r U V W + 3*z*imagBlock n C D r U V W
  norm : (C^3+n*D^3)^2*D^3*(s^2+3*z^2)*d = 4*gBlock n C D r

theorem Coordinates.scale [CommRing K] {n C D r U V W s z d : K}
    (hc : Coordinates n C D r U V W s z d) (e : K) :
    Coordinates n (e^2*C) (e^2*D) (e*r) (e*U) (e*V) (e*W) s z d := by
  constructor
  · rw [realBlock_scale,imagBlock_scale,A_scale]
    linear_combination e^12 * hc.trace
  rw [gBlock_scale,A_scale]
  linear_combination e^18 * hc.norm

theorem Coordinates.cast [CommRing K] {n C D r U V W s z d : ℤ}
    (hc : Coordinates n C D r U V W s z d) :
    Coordinates (n:K) C D r U V W s z d := by
  obtain ⟨tr,no⟩ := hc
  constructor
  · have ht := congrArg (fun i : ℤ => (i : K)) tr
    simp only [realBlock,imagBlock,realNorm,imagNorm] at ht
    push_cast at ht
    exact ht
  have ho := congrArg (fun i : ℤ => (i : K)) no
  simp only [gBlock,N] at ho
  push_cast at ho
  exact ho

def diff (T : Eis) := T.re - T.im

theorem ell_norm (T : Eis) : ell T ^ 2 + 3*diff T ^ 2 = 4*T.norm := by
  rw [norm_formula]
  unfold ell diff
  ring

theorem ell_J (T : Eis) (X Y : ℤ) : ell (T*J X Y) = ell T*X + 3*diff T*Y := by
  simp only [ell,J,diff,re_mul,im_mul]
  ring

theorem ell_square (T V : Eis) (m : ℤ) :
    ell (T*((m:Eis)^2*V)) = m^2*ell (T*V) := by
  simp only [ell,pow_two,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id]
  ring

section
variable {n C D r Y d : ℤ} {U : Vec ℤ} {T V : Eis}

theorem of_row (w : Row n C D r Y d T V U) (eq : d = ell (T*V)) :
    Coordinates n C D r U.r U.s U.t (ell T) (diff T) d := by
  constructor
  · rw [← ell_J,← psi_eq,w.pair,ell_square,eq]
    rfl
  rw [ell_norm]
  change A n C D ^ 2*D^3*(4*T.norm)*d = 4*N n (G n C D r)
  rw [w.factor]
  ring


end

/-- The two normalized equations with all denominators cleared. -/
structure Equations [CommRing K] (k x T s z d : K) : Prop where
  trace : alpha x ^ 2*d = s*evalE x ((alpha x*T)^2) +
    3*z*(alpha x*T)*evalI x ((alpha x*T)^2)
  norm : alpha x ^ 2*delta x ^ 3*(s^2+3*z^2)*d = 4*k^3*evalG x ((alpha x*T)^2)

section
variable [Field K] {k n r x T s z d : K}

theorem normalize (hc : Coordinates n (k^4+8*n*k) (4*(k^3-n)) r (-k^2) (2*k) 2 s z d)
    (hk : k ≠ 0) (hn : n = k^3*x) (hr : r = k^2*(alpha x*T)) :
    Equations k x T s z d := by
  rw [hn,hr,show k^4+8*(k^3*x)*k = k^4*a x by unfold a; ring,
    show 4*(k^3-k^3*x) = k^3*delta x by unfold delta b; ring] at hc
  obtain ⟨tr,no⟩ := hc
  rw [A_eq,realBlock_eq,imagBlock_eq] at tr
  rw [A_eq,gBlock_eq] at no
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 24 hk)
    linear_combination tr
  apply mul_left_cancel₀ (pow_ne_zero 33 hk)
  linear_combination no

variable [CharZero K]

theorem Equations.norm_eq (he : Equations k x T s z d) (hx : Good x) :
    (s^2+3*z^2)*d = 4*k^3*g x T := by
  unfold g
  rw [← mul_div_assoc,eq_div_iff (mul_ne_zero (pow_ne_zero _ hx.alpha_ne)
    (pow_ne_zero _ hx.delta_ne))]
  linear_combination he.norm

theorem Equations.trace_eq (he : Equations k x T s z d) (hx : Good x)
    (ht : T ≠ 0) (hi : evalI x ((alpha x*T)^2) ≠ 0) :
    d = H x T*(z - lam x T*s) := by
  unfold H lam
  have hd := mul_ne_zero (mul_ne_zero (by norm_num : (3:K) ≠ 0)
    (mul_ne_zero hx.alpha_ne ht)) hi
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hx.alpha_ne),mul_sub,
    ← mul_assoc (3*(alpha x*T)*evalI x ((alpha x*T)^2)) _ s,
    ← mul_div_assoc,mul_div_cancel_left₀ _ hd]
  linear_combination he.trace

end

#print axioms Coordinates.scale
#print axioms Coordinates.cast
#print axioms of_row
#print axioms normalize
#print axioms Equations.norm_eq
#print axioms Equations.trace_eq

end ThreeCubesResearch.CubicBalance.SkewAlgebra
