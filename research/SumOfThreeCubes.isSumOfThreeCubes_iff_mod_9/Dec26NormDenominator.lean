import Dec26NormLink

/-! If M = v²-a³ is positive, a = 2 mod 4, v is prime to six
and a,v are coprime, every denominator for a pair on 2M shares
a prime factor with a. -/
namespace ThreeCubesResearch.NormParity

theorem midpoint {X Y M t : ℤ} (h : X^3+Y^3=2*M*t^3) :
    ∃ m l : ℤ, X=m+l ∧ Y=m-l ∧ M*t^3=m*(m^2+3*l^2) := by
  have d : (2:ℤ) ∣ X+Y := by
    have h' := congrArg (fun i : ℤ => (i : ZMod 2)) h
    push_cast at h'
    have e : ∀ a b c d : ZMod 2, a^3+b^3=2*c*d^3 → a+b=0 := by decide
    have k := (ZMod.intCast_zmod_eq_zero_iff_dvd (X+Y) 2).mp (by
      push_cast
      exact e _ _ _ _ h')
    exact k
  obtain ⟨m,hm⟩ := d
  have he : Y=m-(X-m) := by omega
  refine ⟨m,X-m,by omega,he,?_⟩
  rw [he] at h
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination -h

theorem gcd_pair {m t : ℤ} (hm : 0<m) (ht : 0<t) :
    ∃ c b g : ℤ, 0<c ∧ 0<b ∧ IsCoprime c b ∧ m=c*g ∧ t=b*g := by
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le ht.le
  obtain ⟨c,b,cop,e1,e2⟩ := Nat.exists_coprime m t
  have c1 : c≠0 := fun h => by simp [h] at e1; omega
  have b1 : b≠0 := fun h => by simp [h] at e2; omega
  exact ⟨c,b,m.gcd t,by omega,by omega,cop.isCoprime,by exact_mod_cast e1,by exact_mod_cast e2⟩

theorem denominator_obstruction {a v X Y t : ℤ}
    (ha : a%4=2) (hv : ¬ 2∣v) (v3 : ¬ 3∣v)
    (hM : 0<v^2-a^3) (vac : IsCoprime v a)
    (ht : 0<t) (prim : IsCoprime X t)
    (eq : X^3+Y^3=2*(v^2-a^3)*t^3) : ¬ IsCoprime t a := by
  intro tc
  obtain ⟨m,l,hX,_,e⟩ := midpoint eq
  have hm : 0 < m := by
    by_contra! hn
    have hpos : 0 < (v^2-a^3)*t^3 := by positivity
    rw [e] at hpos
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))) hpos
  have hp : IsCoprime (v^2-a^3) a := by
    rw [pow_succ a 2, sub_eq_add_neg, ← neg_mul]
    exact vac.pow_left.add_mul_right_left _
  have ma := hp.mul_left (tc.pow_left (m:=3))
  rw [e] at ma
  obtain ⟨c,b,g,hc,hb,cb,ec,eb⟩ := gcd_pair hm ht
  rw [ec] at ma
  have ac := ma.of_mul_left_left.of_mul_left_left
  have ho : ¬ 2∣b*g := by
    rw [← eb]
    exact fun ht => (show ¬IsUnit (2:ℤ) by decide) (tc.isUnit_of_dvd' ht (by omega))
  have prim3 : 3∣g → 3∣l → False := by
    intro dg dl
    rw [hX,ec,eb] at prim
    exact (show ¬IsUnit (3:ℤ) by decide) (prim.isUnit_of_dvd'
      (dvd_add (dvd_mul_of_dvd_right dg _) dl) (dvd_mul_of_dvd_right dg _))
  refine no_reduced_midpoint (l:=l) hc hb ac cb ha hv v3 ho prim3 ?_
  rw [ec,eb] at e
  have hg : g≠0 := by intro hg; simp [hg] at eb; omega
  apply mul_left_cancel₀ hg
  linear_combination e

theorem no_integer_pair {a v : ℤ} (ha : a%4=2) (hv : ¬ 2∣v)
    (v3 : ¬ 3∣v) (hM : 0<v^2-a^3) (vac : IsCoprime v a) (x y : ℤ) :
    x^3+y^3≠2*(v^2-a^3) := by
  intro h
  exact denominator_obstruction (X:=x) (Y:=y) (t:=1) ha hv v3 hM vac
    (by decide) isCoprime_one_right (by simpa using h) isCoprime_one_left

end ThreeCubesResearch.NormParity
