import Dec26Image63TwoLocal

/-! Combining two rational points on the same affine Fermat cubic.
We use an explicitly rescaled chord at 2 and 3, with no rank hypotheses. -/

namespace ThreeCubesResearch.StrictReview
open LocalHalf

private theorem two_unit {a b p q u v l w : ℤ} (ha : ¬2∣a) (hp : 2∣p) (hq : ¬2∣q)
    (hw : q^3=3*w) (hv : v=a^2*w*(a^2-a*b+b^2)+(b-a)*p^3*u*l-p^2*q*(a^2-a*b+b^2)*l) :
    ¬2 ∣ v := by
  have a₀ := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
  have q₀ := mt (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hq
  have p₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd p 2).mpr hp
  have hw' : (q:ZMod 2)^3=3*w := by
    simpa using congrArg (fun n : ℤ => (n:ZMod 2)) hw
  have w₀ : (w:ZMod 2)≠0 := by intro h; rw [h,mul_zero] at hw'; exact pow_ne_zero 3 q₀ hw'
  have n : (a:ZMod 2)^2-a*b+(b:ZMod 2)^2≠0 :=
    (by decide : ∀ a b : ZMod 2, a≠0 → a^2-a*b+b^2≠0) _ _ a₀
  rw [hv]
  apply mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
  push_cast
  simp only [p₀,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,sub_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ a₀) w₀) n

private theorem mix {D a b p c e q : ℤ} (hD : D≠0)
    (P : a^3+b^3=D*p^3) (Q : c^3+e^3=D*q^3)
    (ha : ¬2∣a) (hp : 2∣p) (hq : ¬2∣q)
    (hc : ¬3∣c) (hp' : ¬3∣p) (hq' : 3∣q) :
    ∃ X Y Z : ℤ, X^3+Y^3=D*Z^3 ∧ ¬2∣Z ∧ ¬3∣Z := by
  have cq : 3 ∣ c+e := by
    have q₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mpr hq'
    have h : (c:ZMod 3)^3+(e:ZMod 3)^3=D*(q:ZMod 3)^3 := by
      simpa using congrArg (fun n : ℤ => (n:ZMod 3)) Q
    have cub : ∀ t : ZMod 3, t^3=t := by decide
    rw [q₀,cub,cub,cub,mul_zero] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using h)
  obtain ⟨k,hk⟩ := cq
  obtain ⟨t,ht⟩ := hq'
  let M := a^2-a*b+b^2
  let L := 3*k^2-c*e
  let W := 9*t^3
  have Wq : q^3=3*W := by unfold W; rw [ht]; ring
  have NL : c^2-c*e+e^2=3*L := by
    unfold L
    linear_combination (c+e+3*k)*hk
  have PM : (a+b)*M=D*p^3 := by unfold M; linear_combination P
  have QL : (c+e)*L=D*W := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination Q - (c+e)*NL + D*Wq
  let U := a*(c-e)*W*M+p^3*e^2*L-p*q^2*M*L
  let V := a^2*W*M+(b-a)*p^3*e*L-p^2*q*M*L
  have Ueq : D*U=(a*c^2+b*e^2-D*p*q^2)*M*L := by
    unfold U
    linear_combination -a*(c-e)*M*QL - e^2*L*PM
  have Veq : D*V=(a^2*c+b^2*e-D*p^2*q)*M*L := by
    unfold V
    linear_combination -a^2*M*QL - (b-a)*e*L*PM
  have cross : (a*c^2+b*e^2-D*p*q^2)*V=(a^2*c+b^2*e-D*p^2*q)*U := by
    apply mul_left_cancel₀ hD
    linear_combination (a*c^2+b*e^2-D*p*q^2)*Veq - (a^2*c+b^2*e-D*p^2*q)*Ueq
  refine ⟨a*U-c*V,b*U-e*V,p*U-q*V,?_,?_,?_⟩
  · linear_combination U^3*P - V^3*Q + 3*U*V*cross
  · have v₀ : ¬2 ∣ V := two_unit (b:=b) (u:=e) (l:=L) ha hp hq Wq rfl
    intro h
    have hqv : 2 ∣ q*V := (dvd_sub_right (dvd_mul_of_dvd_left hp U)).mp h
    exact (not_or.mpr ⟨hq,v₀⟩) (Int.prime_two.dvd_mul.mp hqv)
  · have c₀ := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc
    have p₀ := mt (ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp'
    have e₀ : (e:ZMod 3)≠0 := by
      have h : (c:ZMod 3)+e=3*k := by
        simpa using congrArg (fun n : ℤ => (n:ZMod 3)) hk
      intro he
      rw [he,add_zero,show (3:ZMod 3)=0 by decide,zero_mul] at h
      exact c₀ h
    apply mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
    unfold U W L
    rw [ht]
    push_cast
    simp [show (3:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide,c₀,e₀,p₀]


private theorem clear {D : ℤ} {x y : ℚ} (e : x^3+y^3=D) :
    x.num^3+y.num^3=D*(x.den:ℤ)^3 := by
  have den := same_den e
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←den,←e]
  ring

private theorem num_unit {x : ℚ} {p : ℕ} (hp : Nat.Prime p) (d : p ∣ x.den) :
    ¬(p:ℤ) ∣ x.num := by
  intro n
  have h := Int.natAbs_dvd_natAbs.mpr n
  rw [Int.natAbs_natCast] at h
  exact hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd h d)

private theorem retain {p : ℕ} {a b : ℤ} (n : ¬(p:ℤ) ∣ b) : ¬p ∣ ((a:ℚ)/b).den := by
  intro h
  have hd := Rat.den_dvd a b
  rw [Rat.divInt_eq_div] at hd
  exact n (dvd_trans (by exact_mod_cast h) hd)

/-- Separate rational witnesses on the same slice can be combined at
two and three by one chord, for every integer level. -/
theorem combine {D : ℤ} {a b c e : ℚ}
    (P : a^3+b^3=D) (Q : c^3+e^3=D)
    (hP : ¬3∣a.den) (hQ : ¬2∣c.den) :
    ∃ x y : ℚ, x^3+y^3=D ∧ ¬2∣x.den ∧ ¬3∣x.den ∧ ¬2∣y.den ∧ ¬3∣y.den := by
  by_cases hD : D=0
  · exact ⟨0,0,by simp [hD]⟩
  by_cases p : 2 ∣ a.den
  case neg => exact ⟨a,b,P,p,hP,by rwa [←same_den P],by rwa [←same_den P]⟩
  by_cases q : 3 ∣ c.den
  case neg => exact ⟨c,e,Q,hQ,q,by rwa [←same_den Q],by rwa [←same_den Q]⟩
  obtain ⟨X,Y,Z,m,u,v⟩ := mix hD (clear P) (clear Q)
    (by exact_mod_cast num_unit Nat.prime_two p) (by exact_mod_cast p) (by exact_mod_cast hQ)
    (by exact_mod_cast num_unit Nat.prime_three q) (by exact_mod_cast hP) (by exact_mod_cast q)
  have u' : ¬((2:ℕ):ℤ) ∣ Z := by exact_mod_cast u
  have v' : ¬((3:ℕ):ℤ) ∣ Z := by exact_mod_cast v
  refine ⟨(X:ℚ)/Z,(Y:ℚ)/Z,?_,retain u',retain v',retain u',retain v'⟩
  have z : (Z:ℚ) ≠ 0 := by
    exact_mod_cast (show Z ≠ 0 from fun h => u (h.symm ▸ dvd_zero 2))
  rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ z)]
  exact_mod_cast m

end ThreeCubesResearch.StrictReview
