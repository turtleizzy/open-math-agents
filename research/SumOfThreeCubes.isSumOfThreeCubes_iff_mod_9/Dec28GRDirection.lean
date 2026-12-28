import Dec26Cassels

/-!
A restriction on every Pell unit associated with a primitive rational direction
of the three-cube surface. No square condition on the residual is imposed.
-/

namespace ThreeCubesResearch.GRDirection
open TripleReciprocity

variable {A Y R X d n x y z t k : ℤ}

/-- If the primes off three all divide either the sum or the difference,
    the ramified symbol is trivial. -/
theorem split_pair (hn : ¬3∣n) (ht : ¬3∣t)
    (eq : x^3+y^3+z^3=3*n*t^3)
    (reg : IsCoprime n (x^2-x*y+y^2))
    (hc : ∀ p : ℤ, Prime p → p∣n → p∣(x+y)*(x-y)) : 9∣x-y := by
  have hd : Hard (3*n) := by unfold Hard;omega
  let l := n.natAbs.primeFactorsList
  have primes : ∀ q∈3::l, Nat.Prime q := by
    rw [List.forall_mem_cons]
    exact ⟨Nat.prime_three,fun _ h => Nat.prime_of_mem_primeFactorsList h⟩
  have hl : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n := by
    unfold l
    rw [Nat.prod_primeFactorsList (by omega : n.natAbs≠0)]
    rcases Int.natAbs_eq n with h|h <;> omega
  have hl' : ((3::l).prod:ℤ)=3*n ∨ ((3::l).prod:ℤ)= -(3*n) := by
    rw [List.prod_cons,Nat.cast_mul,Nat.cast_ofNat]
    rcases hl with h|h <;> rw [h] <;> simp
  have h₃ := (hard_residues (scale hd ht) eq).2.2.1
  rw [norm_factor] at h₃
  have hcop := (Int.prime_three.coprime_iff_not_dvd.mpr h₃).mul_left reg
  have hb := homogeneous hd ht eq primes hl' hcop
  rw [←norm_factor] at hcop
  apply remove_others (regular primes hl' hcop) hb
  intro q hq
  have dvd : (q:ℤ)∣n := by
    have hv : (q:ℤ)∣(l.prod:ℤ) := Int.ofNat_dvd.mpr (List.dvd_prod hq)
    rcases hl with e|e <;> rw [e] at hv <;> simpa using hv
  have pr := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactorsList hq)
  rw [square_factor,neg_mul]
  exact ⟨by intro h;subst q;exact hn dvd,dvd_neg.mpr (hc q pr dvd)⟩

private theorem prime_four {p : ℤ} (hp : Prime p) (ho : ¬p∣2) : ¬p∣4 :=
  fun h => ho (hp.dvd_of_dvd_pow (n:=2) (show p∣2^2 by norm_num;exact h))

private theorem good (cop : IsCoprime A Y) (hr : A^3+4*Y^3=3*R)
    (hu : X^2+A*R*d^2=4)
    {p : ℤ} (hp : Prime p) (ho : ¬p∣2) (h₃ : ¬p∣3) (hx : p∣X*R) :
    ¬p∣X^2*A^2+3*R^2*d^2 := by
  intro h
  have h₄ := prime_four hp ho
  have hn : ¬p∣X ∨ ¬p∣R*d := by
    by_contra! hb
    apply h₄
    rw [←hu,show A*R*d^2=A*d*(R*d) by ring]
    exact dvd_add (dvd_pow hb.1 (by decide)) (dvd_mul_of_dvd_right hb.2 _)
  rcases hp.dvd_or_dvd hx with ha|hb
  · have hd := (dvd_add_right (dvd_mul_of_dvd_left (dvd_pow ha (by decide)) _)).mp h
    rw [show 3*R^2*d^2=3*(R*d)^2 by ring] at hd
    exact hn.resolve_left (not_not.mpr ha) (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_left h₃))
  · have hy := (dvd_add_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow hb (by decide)) 3) _)).mp h
    have hnx := hn.resolve_right (not_not.mpr (dvd_mul_of_dvd_left hb d))
    have ha := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hy).resolve_left (fun h => hnx (hp.dvd_of_dvd_pow h)))
    have ht : p∣4*Y^3 := (dvd_add_right (dvd_pow ha (by decide))).mp
      (show p∣A^3+4*Y^3 by rw [hr];exact dvd_mul_of_dvd_right hb _)
    exact hp.not_isUnit (cop.isUnit_of_dvd' ha
      (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd ht).resolve_left h₄)))

private theorem test (cop : IsCoprime A Y) (hr : A^3+4*Y^3=3*R)
    (hr₃ : ¬3∣R) (hu : X^2+A*R*d^2=4)
    (hk : k∣4) (ht : ¬3∣t) (hn : n∣X*R) (hu₃ : ¬3∣X)
    (hn₂ : 2∣n → ¬2∣x^2-x*y+y^2 ∧ 2∣(x+y)*(x-y))
    (hx : k*x=X*A+R*d) (hy : k*y=X*A-R*d) (hz : k*z=2*X*Y)
    (hl : k^3*(3*n*t^3)=24*X*R) : 9∣d := by
  have hn₃ : ¬3∣n := fun h => (Int.prime_three.dvd_or_dvd (h.trans hn)).elim hu₃ hr₃
  have hkn : k≠0 := by intro h;rw [h] at hk;norm_num at hk
  have hF : x^3+y^3+z^3=3*n*t^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hkn)
    rw [mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow,hx,hy,hz,hl]
    linear_combination 2*X^3*hr+6*X*R*hu
  have hN : k^2*(x^2-x*y+y^2)=X^2*A^2+3*R^2*d^2 := by
    rw [show k^2*(x^2-x*y+y^2)=(k*x)^2-(k*x)*(k*y)+(k*y)^2 by ring,hx,hy]
    ring
  have hD : k^2*((x+y)*(x-y))=4*A*d*(X*R) := by
    rw [show k^2*((x+y)*(x-y))=(k*x+k*y)*(k*x-k*y) by ring,hx,hy]
    ring
  have reg : IsCoprime n (x^2-x*y+y^2) := by
    apply isCoprime_of_prime_dvd (by omega)
    intro p hp hp₁ hp₂
    have h₂ : ¬p∣2 := by
      intro h
      by_cases he : 2∣n
      · exact hp.not_isUnit ((Int.prime_two.coprime_iff_not_dvd.mpr (hn₂ he).1).isUnit_of_dvd' h hp₂)
      · exact hp.not_isUnit ((Int.prime_two.coprime_iff_not_dvd.mpr he).isUnit_of_dvd' h hp₁)
    have h₃ : ¬p∣3 := fun h =>
      hp.not_isUnit ((Int.prime_three.coprime_iff_not_dvd.mpr hn₃).isUnit_of_dvd' h hp₁)
    exact good cop hr hu hp h₂ h₃ (hp₁.trans hn)
      (by rw [←hN];exact dvd_mul_of_dvd_right hp₂ _)
  have hv : 9∣x-y := by
    apply split_pair hn₃ ht hF reg
    intro p hp hpn
    by_cases he : p∣2
    · have h₂ : 2∣n := by
        by_contra h
        exact hp.not_isUnit ((Int.prime_two.coprime_iff_not_dvd.mpr h).isUnit_of_dvd' he hpn)
      exact he.trans (hn₂ h₂).2
    have hq : ¬p∣k^2 := fun h => prime_four hp he ((hp.dvd_of_dvd_pow h).trans hk)
    apply (hp.dvd_or_dvd _).resolve_left hq
    rw [hD]
    exact dvd_mul_of_dvd_right (hpn.trans hn) _
  have hv' : 9∣2*R*d := by
    rw [show 2*R*d=k*(x-y) by linear_combination -hx+hy]
    exact dvd_mul_of_dvd_right hv _
  have hcop : IsCoprime 3 (2*R) := Int.prime_three.coprime_iff_not_dvd.mpr (by omega)
  exact (hcop.pow_left (m:=2)).dvd_of_dvd_mul_left hv'

private theorem unit_mul {p q : ℤ} (hp : ¬2∣p) (hq : ¬2∣q) : ¬2∣p*q :=
  fun h => (Int.prime_two.dvd_or_dvd h).elim hp hq

theorem unit_three (hr : A^3+4*Y^3=3*R) (hr₃ : ¬3∣R)
    (hu : X^2+A*R*d^2=4) : ¬3∣A ∧ ¬3∣X := by
  have test : ∀ a b r : ZMod 9, a^3+4*b^3=3*r → 3*r≠0 → 3*a≠0 ∧ 3*a*r=6 :=
    by decide +kernel
  have test' : ∀ x d : ZMod 9, 3*x^2+6*d^2=3 → 3*x≠0 := by decide +kernel
  have aux : ∀ a : ℤ, ¬3∣a ↔ 3*(a:ZMod 9)≠0 := by
    intro a
    rw [show (3:ZMod 9)=((3:ℤ):ZMod 9) by decide,←Int.cast_mul,Ne,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num;omega
  have h := congrArg (fun t : ℤ => (t:ZMod 9)) hr
  have h' := congrArg (fun t : ℤ => (t:ZMod 9)) hu
  push_cast at h h'
  obtain ⟨ha,hb⟩ := test _ _ _ h ((aux _).mp hr₃)
  refine ⟨(aux _).mpr ha,(aux _).mpr (test' _ (d:ZMod 9) ?_)⟩
  have e : (12:ZMod 9)=3 := by decide
  linear_combination 3*h'-(d:ZMod 9)^2*hb+e

/-- Every norm-four Pell point of a primitive direction has second
    coordinate divisible by nine. -/
theorem primitive (cop : IsCoprime A Y) (hr : A^3+4*Y^3=3*R)
    (hr₃ : ¬3∣R) (hu : X^2+A*R*d^2=4) : 9∣d := by
  have hx₃ := (unit_three hr hr₃ hu).2
  by_cases ha : 2∣A
  · have hy : ¬2∣Y := fun h => Int.prime_two.not_isUnit (cop.isUnit_of_dvd' ha h)
    have hy₃ : ¬2∣Y^3 := fun h => hy (Int.prime_two.dvd_of_dvd_pow h)
    obtain ⟨a,rfl⟩ := ha
    have hr' : 8*a^3+4*Y^3=3*R := by linear_combination hr
    obtain ⟨b,rfl⟩ : 4∣R := by omega
    have hb : ¬2∣b := by omega
    have hu' : X^2+8*(a*b*d^2)=4 := by linear_combination hu
    obtain ⟨v,rfl⟩ := Int.prime_two.dvd_of_dvd_pow (show 2∣X^2 by omega)
    have hv : ¬2∣v := by
      have hj : v^2+2*(a*b*d^2)=1 := by apply mul_left_cancel₀ (by decide : (4:ℤ)≠0);linear_combination hu'
      intro h
      have hj' := dvd_pow h (by decide : 2≠0)
      omega
    apply test (x:=v*a+b*d) (y:=v*a-b*d) (z:=v*Y) (n:=v*b) (t:=1)
      cop hr hr₃ hu (by decide : (4:ℤ)∣4) (by decide) ⟨8,by ring⟩ hx₃
      (fun h => False.elim (unit_mul hv hb h)) <;> ring
  have hA : ¬2∣A^3 := fun h => ha (Int.prime_two.dvd_of_dvd_pow h)
  have hR : ¬2∣R := by omega
  by_cases hx : 2∣X
  · obtain ⟨v,rfl⟩ := hx
    have hd : 2∣d := by
      have hp : 2∣A*R*d^2 := by
        rw [show A*R*d^2=4-4*v^2 by linear_combination hu]
        omega
      exact Int.prime_two.dvd_of_dvd_pow ((Int.prime_two.dvd_or_dvd hp).resolve_left
        (unit_mul ha hR))
    obtain ⟨u,rfl⟩ := hd
    have hh : v^2+A*R*u^2=1 := by
      apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
      linear_combination hu
    have ho : ¬2∣(v*A+R*u)^2-(v*A+R*u)*(v*A-R*u)+(v*A-R*u)^2 := by
      have ht : ∀ a b x y : ZMod 2, a≠0 → b≠0 → x^2+a*b*y^2=1 →
          (x*a+b*y)^2-(x*a+b*y)*(x*a-b*y)+(x*a-b*y)^2≠0 := by decide +kernel
      have va := mt (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp ha
      have vr := mt (ZMod.intCast_zmod_eq_zero_iff_dvd R 2).mp hR
      have he := congrArg (fun p : ℤ => (p:ZMod 2)) hh
      intro he'
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr he'
      push_cast at he hd
      exact ht _ _ _ _ va vr he hd
    apply test (x:=v*A+R*u) (y:=v*A-R*u) (z:=2*v*Y) (n:=2*v*R) (t:=1)
      cop hr hr₃ hu (by decide : (2:ℤ)∣4) (by decide) (dvd_refl _) hx₃
      (fun _ => ⟨ho,⟨2*v*A*R*u,by ring⟩⟩) <;> ring
  apply test (x:=X*A+R*d) (y:=X*A-R*d) (z:=2*X*Y) (n:=X*R) (t:=2)
    cop hr hr₃ hu (by decide : (1:ℤ)∣4) (by decide) (dvd_refl _) hx₃
    (fun h => False.elim (unit_mul hx hR h)) <;> ring

/-- No coprimality is required after rescaling the second coordinate. -/
theorem direction (hr : A^3+4*Y^3=3*R) (hr₃ : ¬3∣R)
    (hu : X^2+A*R*d^2=4) : 9∣d := by
  have ha := (unit_three hr hr₃ hu).1
  obtain ⟨g,a,y,hg,hy,c⟩ := remove_gcd (show A≠0 by omega) Y
  subst A Y
  have hg₃ : ¬3∣g := fun h => ha (dvd_mul_of_dvd_left h _)
  have hv : 3∣a^3+4*y^3 := by
    apply (Int.prime_three.dvd_or_dvd (show (3:ℤ)∣g^3*(a^3+4*y^3) from
      ⟨R,by linear_combination hr⟩)).resolve_left
    exact fun h => hg₃ (Int.prime_three.dvd_of_dvd_pow h)
  obtain ⟨r,hh⟩ := hv
  have he : R=g^3*r := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination g^3*hh-hr
  subst R
  have hr₀ : ¬3∣r := fun h => hr₃ (dvd_mul_of_dvd_right h _)
  have hu' : X^2+a*r*(g^2*d)^2=4 := by linear_combination hu
  have hco := Int.prime_three.coprime_iff_not_dvd.mpr hg₃
  exact ((hco.pow_left (m:=2)).pow_right (n:=2)).dvd_of_dvd_mul_left (primitive c hh hr₀ hu')

#print axioms split_pair
#print axioms primitive
#print axioms direction

end ThreeCubesResearch.GRDirection
