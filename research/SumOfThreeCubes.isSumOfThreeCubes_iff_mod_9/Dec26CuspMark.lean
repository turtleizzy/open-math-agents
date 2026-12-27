import Dec26CuspShift

/-! A prime of our choice can divide the first discriminant factor
to exact exponent one. -/
namespace ThreeCubesResearch.CuspIndex

variable {s F G z d c k u p : ℤ}

theorem nonsquare (hp : Prime p) (hu : p ∣ u) (hu' : ¬p^2 ∣ u)
    {v : ℤ} (hv : ¬p ∣ v) : ¬ IsSquare (u^3*v) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hu
  have hpy : ¬p ∣ y := by
    intro h
    exact hu' (by rw [hy,sq]; exact mul_dvd_mul_left _ h)
  have hpx : p ∣ x := by
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [sq,←hx,hy]
    exact ⟨p^2*y^3*v,by ring⟩
  obtain ⟨w,rfl⟩ := hpx
  have he : p*y^3*v=w^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    rw [hy] at hx
    linear_combination hx
  have hpw : p ∣ w := hp.dvd_of_dvd_pow (n:=2)
    (by rw [←he]; exact ⟨y^3*v,by ring⟩)
  obtain ⟨q,rfl⟩ := hpw
  have hd : p ∣ y^3*v := by
    refine ⟨q^2,?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination he
  exact hpy (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_right hv))

theorem single (hp : Prime p) (hn : ¬ p ∣ 12*s*z)
    (u : ℤ) : ∃ w : ℤ, p ∣ u+12*s*z*w ∧ ¬p^2 ∣ u+12*s*z*w := by
  obtain ⟨a,b,hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).pow_left (m:=2)
  refine ⟨b*(p-u),?_,?_⟩
  · exact ⟨1-a*p*(p-u),by linear_combination (p-u)*hab⟩
  · rintro ⟨t,ht⟩
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    refine ⟨t+a*(p-u),?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination ht-(p-u)*hab

theorem mark (hp : Prime p) (hn : ¬p ∣ (12*s*z)*(3*s*d)*(3*s*G)*4)
    (he : Pair s F G z d c k u) :
    ∃ c' k' u' : ℤ, Pair s F G z d c' k' u' ∧
      p ∣ u' ∧ ¬p^2 ∣ u' ∧ k'≠0 ∧ ¬IsSquare (u'^3*(u'+4*c'*k')) := by
  have hn1 : ¬p ∣ 12*s*z := fun h => hn (((h.mul_right _).mul_right _).mul_right _)
  obtain ⟨w,hu,hu'⟩ := single hp hn1 u
  obtain ⟨C,K,U,h,hU,hU'⟩ :
      ∃ C K U : ℤ, Pair s F G z d C K U ∧ p ∣ U ∧ ¬p^2 ∣ U :=
    ⟨_,_,_,shift he w,hu,hu'⟩
  have hC : ¬ p ∣ C := by
    intro hx
    have hd : p ∣ 3*s*d := by
      rw [←dvd_neg,←neg_mul,←neg_mul,←h.2.1]
      exact dvd_add (hU.mul_left _) (hx.mul_right _)
    exact hn (((hd.mul_left _).mul_right _).mul_right _)
  have hK : ¬ p ∣ K := by
    intro hx
    have hg : p ∣ 3*s*G := by
      rw [←dvd_neg,←neg_mul,←neg_mul,←h.2.2]
      exact dvd_add (dvd_add ((dvd_pow hU (by decide : 2≠0)).mul_left _) (hU.mul_left _))
        ((hx.mul_left _).mul_right _)
    exact hn ((hg.mul_left _).mul_right _)
  have hv : ¬p ∣ U+4*C*K := by
    intro et
    have h4 : p ∣ 4*C*K := (dvd_add_right hU).mp et
    exact hn ((((hp.dvd_mul.mp ((hp.dvd_mul.mp h4).resolve_right hK)).resolve_right hC)).mul_left _)
  exact ⟨C,K,U,h,hU,hU',fun e => hK (e ▸ dvd_zero _),nonsquare hp hU hU' hv⟩

theorem regular (he : Pair s F G z d c k u) (hs : s≠0) (hz : z≠0)
    (hd : d≠0) (hG : G≠0) (N : ℕ) :
    ∃ C K U : ℤ, Pair s F G z d C K U ∧ K≠0 ∧ ¬ IsSquare (U^3*(U+4*C*K)) ∧
      ∃ p : ℕ, N<p ∧ p.Prime ∧ (p:ℤ) ∣ U ∧ ¬(p:ℤ)^2 ∣ U := by
  let a := (12*s*z)*(3*s*d)*(3*s*G)*4
  have ha : a≠0 := by unfold a; positivity
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (N+a.natAbs+1)
  have hn : ¬(p:ℤ) ∣ a := by
    intro h
    have e := Int.natAbs_le_of_dvd_ne_zero h ha
    rw [Int.natAbs_natCast] at e
    omega
  obtain ⟨C,K,U,hw,hpU,hnU,hnK,hns⟩ := mark (Nat.prime_iff_prime_int.mp h) hn he
  exact ⟨C,K,U,hw,hnK,hns,p,by omega,h,hpU,hnU⟩

#print axioms nonsquare
#print axioms mark
#print axioms regular

end ThreeCubesResearch.CuspIndex
