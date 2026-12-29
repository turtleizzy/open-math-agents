import Dec29ICNSquareOrders

/-! Exclusion of the nonzero logarithmic Jacobian in outer degree ≥ 4. -/
namespace ThreeCubesResearch.ICN.Binary
open Polynomial

theorem reduced_pair {A B : Poly} (an : A≠0) (bn : B≠0) :
    ∃ U V : Poly, U≠0 ∧ V≠0 ∧ IsCoprime U V ∧ A*V=B*U := by
  obtain ⟨U,ha⟩ := gcd_dvd_left A B
  obtain ⟨V,hb⟩ := gcd_dvd_right A B
  have gn : gcd A B≠0 := fun h => an (by rw [ha,h,zero_mul])
  have un : U≠0 := fun h => an (by rw [ha,h,mul_zero])
  have vn : V≠0 := fun h => bn (by rw [hb,h,mul_zero])
  refine ⟨U,V,un,vn,?_,?_⟩
  swap
  · exact (congrArg (· * V) ha).trans ((mul_right_comm _ U V).trans (congrArg (· * U) hb.symm))
  refine isCoprime_of_prime_dvd (fun h => un h.1) ?_
  intro z hz x y
  have h : gcd A B*z ∣ gcd A B := dvd_gcd
    (dvd_trans (mul_dvd_mul_left _ x) (dvd_of_eq ha.symm))
    (dvd_trans (mul_dvd_mul_left _ y) (dvd_of_eq hb.symm))
  have a : z ∣ 1 := (mul_dvd_mul_iff_left gn).mp (by rwa [mul_one])
  exact hz.not_isUnit (isUnit_of_dvd_one a)

theorem reduced_power {A B U V : Poly} {k : ℕ} (an : A≠0)
    (cop : IsCoprime U V) (eq : A*V=B*U) (h : A^k ∣ A*B^k) : U^k ∣ A := by
  apply cop.pow.dvd_of_dvd_mul_right (z:=V^k)
  apply (mul_dvd_mul_iff_left (pow_ne_zero k an)).mp
  have d := mul_dvd_mul_right h (U^k)
  rw [mul_assoc,←mul_pow B U,←eq,mul_pow,mul_left_comm A (A^k)] at d
  exact d

private theorem quadratic {p U V L : Poly} {k : ℕ} {c : ℚ}
    (hp : Prime p) (d : p.natDegree=3) (un : U≠0) (vn : V≠0) (ln : L≠0)
    (dv : V.natDegree=0) (dl : L.natDegree=2)
    (eq : Balance p (U^(k+1)*L) (U^k*L*V) (k+1) c) : False := by
  have der (T : Poly) (e : ℕ) :
      U*derivative (U^e*T) = U^e*((e:Poly)*derivative U*T+U*derivative T) := by
    cases e with
    | zero => simp
    | succ j => rw [derivative_mul,derivative_pow,Nat.succ_sub_one,map_natCast,pow_succ];ring
  have wt : 3*p*V*derivative L = (C c*U+2*derivative p*V)*L := by
    have y := der (L*V) k
    have yy : derivative (L*V)=derivative L*V := by rw [derivative_mul,derivative_eq_zero.mpr dv,mul_zero,add_zero]
    rw [yy] at y
    unfold Balance at eq
    rw [mul_assoc (U^k) L V,Nat.cast_add,Nat.cast_one] at eq
    have x := der L (k+1)
    rw [Nat.cast_add,Nat.cast_one] at x
    have l := mul_ne_zero (pow_ne_zero k un) ln
    apply mul_left_cancel₀ (mul_ne_zero un (mul_ne_zero (pow_ne_zero (k+1) un) l))
    rw [pow_succ] at eq x ⊢
    linear_combination U*eq - 3*p*(k+1)*(U^k*U*L)*y + 3*p*k*(U^k*(L*V))*x
  have vu : IsUnit V := by
    rw [eq_C_of_natDegree_eq_zero dv] at vn ⊢
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using vn))
  have u3 : IsUnit (3:Poly) := by
    rw [show (3:Poly)=C (3:ℚ) by rw [map_ofNat]]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have cop : IsCoprime L p := hp.coprime_iff_not_dvd.mpr
    (fun h => by have := natDegree_le_of_dvd h ln;omega) |>.symm
  have h : L ∣ 3*p*V*derivative L := ⟨_,wt.trans (mul_comm _ _)⟩
  rw [show (3:Poly)*p*V*derivative L=p*((3*V)*derivative L) by ring] at h
  have z := cop.dvd_of_dvd_mul_left h
  have z' : L ∣ derivative L := by
    have aux := mul_dvd_mul_left (↑(u3.mul vu).unit⁻¹:Poly) z
    have a : (↑(u3.mul vu).unit⁻¹:Poly)*(3*V)=1 := (u3.mul vu).unit.inv_val
    rw [←mul_assoc,a,one_mul] at aux
    exact dvd_trans (dvd_mul_left _ _) aux
  have nd : L.natDegree≠0 := by omega
  exact (natDegree_derivative_lt nd).not_ge (natDegree_le_of_dvd z' (derivative_ne_zero.mpr nd))

theorem no_balance {p A B : Poly} {k : ℕ} {c : ℚ}
    (hp : Prime p) (dp : p.natDegree=3) (an : A≠0) (bn : B≠0)
    (da : A.natDegree=k+3) (db : B.natDegree≤k+2)
    (dv : A^2 ∣ B^3) (eq : Balance p A B (k+1) c) : False := by
  obtain ⟨U,V,un,vn,cop,e⟩ := reduced_pair an bn
  have dv1 : U^(k+1) ∣ A := reduced_power an cop e (eq.dvd hp an bn)
  have dv3 : U^3 ∣ A := by
    apply reduced_power an cop e
    rw [pow_succ',mul_dvd_mul_iff_left an]
    exact dv
  have l := natDegree_le_of_dvd dv1 an
  have s := natDegree_le_of_dvd dv3 an
  rw [natDegree_pow,da] at l s
  have r := congrArg natDegree e
  rw [natDegree_mul an vn,natDegree_mul bn un,da] at r
  have u : U.natDegree=1 := by
    by_contra h
    have lo : 2 ≤ U.natDegree := by omega
    have hi := Nat.mul_le_mul_left (k+1) lo
    omega
  have v : V.natDegree=0 := by omega
  obtain ⟨L,hL⟩ := dv1
  have ln : L≠0 := fun z => an (by rw [hL,z,mul_zero])
  have ld : L.natDegree=2 := by
    rw [hL,natDegree_mul (pow_ne_zero _ un) ln,natDegree_pow,u] at da
    omega
  have b : B=U^k*L*V := by
    apply mul_right_cancel₀ un
    rw [←e,hL,pow_succ]
    ring
  rw [hL,b] at eq
  exact quadratic hp dp un vn ln v ld eq

#print axioms reduced_pair
#print axioms no_balance
end ThreeCubesResearch.ICN.Binary
