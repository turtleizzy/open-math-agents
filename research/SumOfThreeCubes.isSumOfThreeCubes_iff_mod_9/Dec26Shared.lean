import Dec26Rotation

/-! Evaluate the adjusted local symbol directly from the two
numerators. At a divisor of the norm its direction comes entirely
from the shift between the primary and reference associates. -/
namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicLocal CubicPower TripleReciprocity

variable {q m : ℕ} {x y r z t : ℤ} {A : Eis}

lemma shared_value (hp : q.Prime) (hm : m≠0) (co : IsCoprime x y)
    (hr : r≠0) (ht : t≠0) (eq : r^3*(x^3+y^3)+z^3=(m:ℤ)*t^3)
    (hq : q∣N (chart x y)) (hw : Rule m q (chart x y) A) :
    A=root^((shift x y)*(((q-1)/3)*m.factorization q)) := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨ad,cp,ep⟩ := chart_properties co
  have nQ : N (chart x y)≠0 := Int.natAbs_ne_zero.mpr
    (fun h => ad.unit (h.symm ▸ dvd_zero _))
  have nL : ¬(q:ℤ)∣linear x y := fun h =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (cp.isUnit_of_dvd' (Int.natCast_dvd.mpr hq) h)
  obtain ⟨sq,law⟩ := (if_pos hq).mp hw.2
  obtain ⟨f,nf⟩ := reduction sq ad
  have h := law.scaled sq nQ hm nL hr ht (z:=z) (by rw [ep];exact eq) f nf
  obtain ⟨u,hu⟩ := linear_reduction x y f hq nf
  have nu : u≠0 := by
    intro e
    rw [e,zero_pow (by decide : (3:ℕ)≠0),zero_mul] at hu
    exact nL ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu)
  apply faithful sq f hw.1
  · rw [←pow_mul,mul_comm _ 3,pow_mul,primitive_root.pow_eq_one,one_pow]
  · apply mul_right_cancel₀ (pow_ne_zero (((q-1)/3)*m.factorization q) nf)
    rw [h,hu,mul_pow,pow_mul (u^3),unit_cube_power sq nu,one_pow,one_mul,
      mul_pow,map_pow,pow_mul (f root) (shift x y)]

def corrected (q : ℕ) (C : Eis) (j : ℕ) : ℤ :=
  if q∣N C then (j:ℤ)*(((q-1)/3:ℕ):ℤ) else digit q C

lemma im_power {B : Eis} (hb : B^3=1) (e : ℕ) :
    (B^e).im ≡ (e:ℤ)*B.im [ZMOD 3] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    have h : (B^e)^3=1 := by rw [←pow_mul,mul_comm,pow_mul,hb,one_pow]
    exact (RamifiedSymbol.im_prod h hb).trans (Int.ModEq.add_right _ ih)

theorem rule_digit (hp : q.Prime) (hm : m≠0) (co : IsCoprime x y)
    (hr : r≠0) (ht : t≠0) (eq : r^3*(x^3+y^3)+z^3=(m:ℤ)*t^3)
    (hw : Rule m q (chart x y) A) :
    A.im ≡ (m.factorization q:ℤ)*corrected q (chart x y) (shift x y) [ZMOD 3] := by
  unfold corrected
  split_ifs with hq
  · rw [shared_value hp hm co hr ht eq hq hw]
    apply (im_power primitive_root.pow_eq_one _).trans
    rw [show root.im=1 from rfl,Nat.cast_mul,Nat.cast_mul,mul_one,mul_comm _ (m.factorization q:ℤ),
      mul_left_comm]
  · obtain ⟨B,hb,h⟩ := (if_neg hq).mp hw.2
    rw [h,digit_value hp (mt Int.natCast_dvd.mp hq) hb]
    exact im_power (cube_one hb) _

#print axioms shared_value
#print axioms rule_digit
end ThreeCubesResearch.AdjustedCubic
