import Dec26NormCompanion

/-! Tripling on the companion curve removes the alternative at three.
Only polynomial identities and elementary coprimality are needed. -/
namespace ThreeCubesResearch.NormParity

/-- A primitive triple of weighted coordinates for the companion curve. -/
theorem triple_point {v u M : ℤ} (hm : M=v^2-(2*u)^3) (hu : ¬2∣u)
    (hv : ¬2∣v) (v3 : ¬3∣v) (vac : IsCoprime v (2*u)) :
    ∃ A B e : ℤ, A%4=3 ∧ (B^2-A^3)%4=1 ∧ ¬3∣A ∧ ¬3∣B ∧
      IsCoprime B A ∧ B^2-A^3=M*e^6 := by
  let t := u^3
  let A := 8*t^3-96*t^2*M+6*t*M^2+M^3
  let B := v*(t-M)*(8*t^3+228*t^2*M+6*t*M^2+M^3)
  let e := 3*u*(2*t+M)
  have mm : M%4=1 := hm ▸ odd_mod4 (by omega) hv
  have pt : B^2-A^3=M*e^6 := by
    have vv : v^2=8*t+M := by rw [hm]; unfold t; ring
    dsimp [B,A,e]
    rw [mul_pow,mul_pow,vv]
    change (8*t+M)*(t-M)^2*(8*t^3+228*t^2*M+6*t*M^2+M^3)^2-
      (8*t^3-96*t^2*M+6*t*M^2+M^3)^3=M*(3*u*(2*t+M))^6
    unfold t
    ring
  have p2 : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have p3 : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have tm : ¬ 2∣t := fun h => hu (p2.dvd_of_dvd_pow h)
  have cm : (M:ZMod 4)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff M 1 4).mpr mm
  have tr : (t:ZMod 4)=1 ∨ (t:ZMod 4)=3 := by
    rcases show t%4=1 ∨ t%4=3 by omega with h|h
    · left; simpa using (ZMod.intCast_eq_intCast_iff t 1 4).mpr h
    · right; simpa using (ZMod.intCast_eq_intCast_iff t 3 4).mpr h
  have A4 : A%4=3 := by
    apply (ZMod.intCast_eq_intCast_iff A 3 4).mp
    unfold A
    push_cast
    rcases tr with h|h <;> rw [h,cm] <;> decide
  have e2 : ¬2∣e := fun h => ((p2.dvd_or_dvd h).elim
    (fun d => (p2.dvd_or_dvd d).elim (by decide) hu) (by omega))
  have h4 : (B^2-A^3)%4=1 := by
    rw [pt]
    have ec : (e:ZMod 4)=1 ∨ (e:ZMod 4)=3 := by
      rcases show e%4=1 ∨ e%4=3 by omega with h|h
      · left; simpa using (ZMod.intCast_eq_intCast_iff e 1 4).mpr h
      · right; simpa using (ZMod.intCast_eq_intCast_iff e 3 4).mpr h
    apply (ZMod.intCast_eq_intCast_iff (M*e^6) 1 4).mp
    push_cast
    rcases ec with h|h <;> rw [h,cm] <;> decide
  have A3 : ¬3∣A := by
    intro h
    apply v3
    apply p3.dvd_of_dvd_pow (n:=6)
    have ht : 3 ∣ v^6-A := by
      refine ⟨168*t^3+96*t^2*M+6*t*M^2,?_⟩
      rw [show v^6=(v^2)^3 by ring, show v^2=8*t+M by rw [hm]; unfold t; ring]
      unfold A
      ring
    simpa using dvd_add ht h
  have B3 : ¬3∣B := by
    intro h
    apply A3
    have hd : 3 ∣ M*e^6 := dvd_mul_of_dvd_right
      (dvd_pow (show 3∣e from dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide)) _
    apply p3.dvd_of_dvd_pow (n:=3)
    rw [← pt] at hd
    simpa using dvd_sub (dvd_pow h (by decide : (2:ℕ) ≠ 0)) hd
  have mv : IsCoprime M (2*u) := by
    rw [hm,pow_succ (2*u) 2,sub_eq_add_neg,← neg_mul]
    exact vac.pow_left.add_mul_right_left _
  have mu := mv.of_mul_right_right
  have mt := mu.pow_right (n:=3)
  have Au : IsCoprime A u := by
    rw [show A=M^3+(8*t^2-96*t*M+6*M^2)*u^2*u by unfold A t; ring]
    exact mu.pow_left.add_mul_right_left _
  have AM : IsCoprime A M := by
    rw [show A=(2*u)^3*u^6+(-96*t^2+6*t*M+M^2)*M by unfold A t; ring]
    exact (mv.symm.pow_left.mul_left mu.symm.pow_left).add_mul_right_left _
  have AE : IsCoprime A (2*t+M) := by
    have c2 : IsCoprime 2 (2*t+M) := p2.coprime_iff_not_dvd.mpr (by omega)
    have c3 : IsCoprime 3 (2*t+M) := by
      apply p3.coprime_iff_not_dvd.mpr
      intro d
      apply v3
      apply p3.dvd_of_dvd_pow (n:=2)
      have he : v^2=2*t+M+3*(2*t) := by rw [hm]; unfold t; ring
      rw [he]; exact dvd_add d (dvd_mul_right _ _)
    have ct : IsCoprime t (2*t+M) := by
      rw [add_comm]; exact mt.symm.add_mul_right_right _
    rw [show A=(2*3*t)^3+(M^2+4*M*t-104*t^2)*(2*t+M) by unfold A; ring]
    exact ((c2.mul_left c3).mul_left ct).pow_left.add_mul_right_left _
  have Ae := ((p3.coprime_iff_not_dvd.mpr A3).symm.mul_right Au).mul_right AE
  have AB : IsCoprime A (B^2) := by
    rw [show B^2=M*e^6+A^2*A by linear_combination pt]
    exact (AM.mul_right (Ae.pow_right (n:=6))).add_mul_right_right _
  rw [sq] at AB
  exact ⟨A,B,e,A4,h4,A3,B3,AB.of_mul_right_left.symm,pt⟩

/-- On every signed level with a marked companion point, all rational
pairs have even denominator. There is no restriction on the sign of M
or on the denominator e of the companion. -/
theorem forced_even {a v M e : ℤ} {x y : ℚ}
    (ha : a%4=2) (hv : ¬ 2∣v) (v3 : ¬ 3∣v)
    (vac : IsCoprime v a) (pt : v^2-a^3=M*e^6)
    (h : x^3+y^3=((2*M:ℤ):ℚ)) : 2∣x.den := by
  obtain ⟨u,hu⟩ : 2∣a := by omega
  rw [hu] at ha pt vac
  obtain ⟨A,B,d,A4,M4,A3,B3,BA,eq⟩ :=
    triple_point pt.symm (by omega) hv v3 vac
  have hx : B^2-A^3=M*(e*d)^6 := by rw [eq]; ring
  exact (companion (Or.inr A4) M4 B3 BA hx h).resolve_right (fun p => A3 p.1)

/-- The test as a coordinate obstruction on the original surface. -/
theorem no_coordinate {a v e n z : ℤ}
    (ha : a%4=2) (hv : ¬ 2∣v) (v3 : ¬ 3∣v)
    (vac : IsCoprime v a) (pt : 2*(v^2-a^3)=(n-z^3)*e^6)
    (x y : ℤ) :
    x^3+y^3+z^3 ≠ n := by
  intro h
  have p : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have he : ¬ 2∣e := by
    rintro ⟨q,rfl⟩
    have d : 4 ∣ (n-z^3)*(2*q)^6 := ⟨16*(n-z^3)*q^6,by ring⟩
    have h4 := odd_mod4 ha hv
    omega
  have hm : 2 ∣ n-z^3 := (p.dvd_or_dvd (show (2:ℤ) ∣ (n-z^3)*e^6 by
    rw [← pt]; exact dvd_mul_right _ _)).resolve_right (fun hh => he (p.dvd_of_dvd_pow hh))
  obtain ⟨M,hm⟩ := hm
  rw [hm,mul_assoc (2:ℤ)] at pt
  have ho := mul_left_cancel₀ p.ne_zero pt
  have hx : (x:ℚ)^3+(y:ℚ)^3=((2*M:ℤ):ℚ) := by
    exact_mod_cast (show x^3+y^3=2*M by omega)
  have bad := forced_even ha hv v3 vac ho hx
  rw [Rat.den_intCast] at bad
  exact (by decide : ¬(2:ℕ)∣1) bad

/-- The extra hypothesis at three really matters. -/
theorem three_required :
    2*((3:ℤ)^2-2^3)=1^3+1^3 := by decide

end ThreeCubesResearch.NormParity
