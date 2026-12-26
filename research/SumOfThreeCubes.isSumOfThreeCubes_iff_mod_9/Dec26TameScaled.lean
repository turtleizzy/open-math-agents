import Dec26Tame

/-! Remove two arbitrary nonzero scaling factors. Only their cubes
enter the equation. In particular they need not be units modulo q. -/
namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual CubicPower QuadraticAlgebra

variable {q d e Q m : ℕ} {x y r t z L : ℤ} [hp : Fact q.Prime]

lemma drop_cubes (sq : q%3=1) (a b : ZMod q) (na : a≠0) (nb : b≠0) (e i : ℕ) :
    (a*b^3)^(((q-1)/3)*(e+3*i))=a^(((q-1)/3)*e) := by
  rw [mul_add,pow_add,kill_exponent sq (mul_ne_zero na (pow_ne_zero 3 nb)) (dvd_mul_right 3 i),
    mul_one,mul_pow,pow_mul (b^3),unit_cube_power sq nb,one_pow,mul_one]

lemma tame_scaled (sq : q%3=1) (hx : (x:ZMod q)≠0) (hy : (y:ZMod q)≠0)
    (hr : r≠0) (ht : t≠0)
    (eq : (q:ℤ)^d*x*r^3+z^3=(q:ℤ)^e*y*t^3) :
    (x:ZMod q)^(((q-1)/3)*e)=(y:ZMod q)^(((q-1)/3)*d) := by
  obtain ⟨i,u,nu,eu⟩ := power_decompose hp.out hr
  obtain ⟨j,v,nv,ev⟩ := power_decompose hp.out ht
  have nu' : (u:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp nu
  have nv' : (v:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp nv
  have ee : (q:ℤ)^(d+3*i)*(x*u^3)+z^3=(q:ℤ)^(e+3*j)*(y*v^3) := by
    rw [eu,ev] at eq
    rw [pow_add,pow_add,pow_mul,pow_mul]
    linear_combination eq
  have hh := tame sq (x:=x*u^3) (y:=y*v^3)
    (by push_cast; exact mul_ne_zero hx (pow_ne_zero _ nu'))
    (by push_cast; exact mul_ne_zero hy (pow_ne_zero _ nv')) ee
  push_cast at hh
  rw [drop_cubes sq _ _ hx nu',drop_cubes sq _ _ hy nv'] at hh
  exact hh

lemma part_unit (hn : m≠0) : ((ordCompl[q] m:ℕ):ZMod q)≠0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_ordCompl hp.out hn)

lemma power_part (q m : ℕ) :
    (q:ℤ)^(m.factorization q)*((ordCompl[q] m:ℕ):ℤ)=(m:ℤ) := by
  exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self m q

theorem tame_norm (sq : q%3=1) (nQ : Q≠0) (hm : m≠0) (nL : ¬(q:ℤ)∣L)
    (hr : r≠0) (ht : t≠0) (eq : r^3*((Q:ℤ)*L)+z^3=(m:ℤ)*t^3) :
    (((ordCompl[q] Q:ℕ):ZMod q)*(L:ZMod q))^(((q-1)/3)*m.factorization q)=
      ((ordCompl[q] m:ℕ):ZMod q)^(((q-1)/3)*Q.factorization q) := by
  have hl : (L:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nL
  have h := tame_scaled (x:=((ordCompl[q] Q:ℕ):ℤ)*L) (y:=((ordCompl[q] m:ℕ):ℤ))
    (d:=Q.factorization q) (e:=m.factorization q) (z:=z) sq
    (by rw [Int.cast_mul,Int.cast_natCast];exact mul_ne_zero (part_unit nQ) hl)
    (by rw [Int.cast_natCast];exact part_unit hm) hr ht
    (by rw [←mul_assoc,power_part,power_part,mul_comm _ (r^3),eq])
  simp only [Int.cast_mul,Int.cast_natCast] at h
  exact h

lemma Rel.scaled {C A : Eis} (sq : q%3=1) (nQ : N C≠0) (hm : m≠0) (nL : ¬(q:ℤ)∣L)
    (hr : r≠0) (ht : t≠0) (eq : r^3*(C.norm*L)+z^3=(m:ℤ)*t^3)
    (law : Rel m q C A) (f : Eis →+* ZMod q) (nf : f C≠0) :
    f A*(f C)^(((q-1)/3)*m.factorization q)=(L:ZMod q)^(((q-1)/3)*m.factorization q) := by
  have h := law f nf
  rw [←tame_norm sq nQ hm nL hr ht (z:=z) (by rw [N_cast];exact eq),
    mul_pow,mul_pow,mul_left_comm (f A)] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (part_unit nQ)) h

#print axioms tame_norm
#print axioms Rel.scaled
end ThreeCubesResearch.AdjustedCubic
