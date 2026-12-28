import Dec27IDOrbitThree

/-! Complete obstruction to split transfer outside the unit cube classes
for levels not divisible by 27. -/
namespace ThreeCubesResearch.ID.Orbit.Transfer

variable {n p q r h k s z u v : ℤ}

private theorem regular {x y : ℤ} (hn : ¬(27:ℤ)∣n)
    (hc : ¬((9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1)) (hs : x+y=s) (he : x^3+y^3+z^3=n)
    {w : ℤ} (hw : s*w= -(3*z*r^2)) :
    ((3:ℤ)∣s → (9:ℤ)∣n) ∧ ∃ u v : ℤ, ¬(3:ℤ)∣u ∧ u*w= -(3*v*r^2) := by
  by_cases hd : (3:ℤ)∣s
  · obtain ⟨h9,h27⟩ := SplitForm.divisible_sum hd hs he
    have hz : (3:ℤ)∣z := by
      by_contra h
      have cl : ∀ a : ZMod 9, a^6=1 → a^3=1 ∨ a^3= -1 := by decide +kernel
      have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (SplitForm.sixth h)
      push_cast at ht
      apply hc
      rcases cl _ (sub_eq_zero.mp ht) with e|e
      · have ha : (9:ℤ)∣z^3-1 := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
          push_cast
          rw [e,sub_self]
        omega
      · have ha : (9:ℤ)∣z^3+1 := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
          push_cast
          rw [e,neg_add_cancel]
        omega
    have hz' : (27:ℤ)∣z^3 := by simpa using pow_dvd_pow_of_dvd hz 3
    have hs' : ¬(9:ℤ)∣s := fun d => hn (by simpa using dvd_add (h27 d) hz')
    obtain ⟨u,rfl⟩ := hd
    obtain ⟨v,rfl⟩ := hz
    exact ⟨fun _ => by omega, u,v,by omega,mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      (by linear_combination hw)⟩
  exact ⟨fun d => (hd d).elim,s,z,hd,hw⟩

private theorem common (hn : ¬(27:ℤ)∣n) (hc : p*q*(p+q)-r^3=n*h^3)
    (hr : (3:ℤ)∣r) (hu : ¬(3:ℤ)∣u)
    (hw : u*(p^2+p*q+q^2)= -(3*v*r^2)) (hd : (3:ℤ)∣p-q) :
    (3:ℤ)∣p ∧ (3:ℤ)∣q ∧ (3:ℤ)∣h := by
  obtain ⟨b,hb⟩ := hd
  obtain ⟨t,rfl⟩ := hr
  have hw' : u*(3*b^2+p*q)= -(9*v*t^2) := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hw-u*(p-q+3*b)*hb
  have h1 : 3∣3*b^2+p*q := (Int.prime_three.dvd_mul.mp
    (show (3:ℤ)∣u*(3*b^2+p*q) from ⟨-(3*v*t^2),by linear_combination hw'⟩)).resolve_left hu
  have h2 := Int.prime_three.dvd_mul.mp (show (3:ℤ)∣p*q by omega)
  have hp : (3:ℤ)∣p := by omega
  have hq : (3:ℤ)∣q := by omega
  refine ⟨hp,hq,?_⟩
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  have he : 27∣n*h^3 := ⟨a*b*(a+b)-t^3,by linear_combination -hc⟩
  by_contra hh
  have co : IsCoprime (27:ℤ) (h^3) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr hh).pow_left.pow_right
  exact hn (co.dvd_of_dvd_mul_right he)

theorem descend {n p q r h k s u v : ℤ} (hn : ¬(27:ℤ)∣n) (hr : r≠0)
    (hc : p*q*(p+q)-r^3=n*h^3)
    (hk : k=3*n*h^3+(p+q)*(p-q)^2)
    (hs : h*k*s=(p-q)^2*r^2)
    (hu : ¬(3:ℤ)∣u) (hw : u*(p^2+p*q+q^2)= -(3*v*r^2))
    (hd : (3:ℤ)∣s → (9:ℤ)∣n) :
    (9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1 := by
  have hd' : (3:ℤ)∣p-q := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    exact (Int.prime_three.dvd_mul.mp
      (show (3:ℤ)∣u*(p-q)^2 from ⟨-v*r^2-u*p*q,by linear_combination hw⟩)).resolve_left hu
  by_cases dr : (3:ℤ)∣r
  · obtain ⟨⟨P,rfl⟩,⟨Q,rfl⟩,⟨H,rfl⟩⟩ := common hn hc dr hu hw hd'
    obtain ⟨R,rfl⟩ := dr
    let K := 3*n*H^3+(P+Q)*(P-Q)^2
    have hk' : k=27*K := by unfold K;linear_combination hk
    exact descend (p:=P) (q:=Q) (h:=H) (k:=K) (r:=R) (v:=v) hn (by omega)
      (mul_left_cancel₀ (by decide : (27:ℤ)≠0) (by linear_combination hc)) rfl
      (mul_left_cancel₀ (by decide : (81:ℤ)≠0) (by linear_combination hs-3*H*s*hk'))
      hu (mul_left_cancel₀ (by decide : (9:ℤ)≠0) (by linear_combination hw)) hd
  exact unit_third hc hk hs hd hd' dr
termination_by r.natAbs
decreasing_by omega

theorem restriction (hn : ¬(27:ℤ)∣n)
    (hc : p*q*(p+q)-r^3=n*h^3)
    (hk : k=3*n*h^3+(p+q)*(p-q)^2)
    (hne : (p-q)*r*(3*h*k)≠0)
    (hs : h*k*s=(p-q)^2*r^2)
    (hz : 3*h*k*z= -(p-q)^2*(p^2+p*q+q^2))
    (hq : s ∣ n-z^3) :
    (9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1 := by
  by_contra hu
  obtain ⟨x,y,hxy,he⟩ := integral hc hk hne hs hz hq
  have hw : s*(p^2+p*q+q^2)= -(3*z*r^2) := by
    have hd := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination s*hz-3*z*hs
  obtain ⟨hd,u,v,hu',hw'⟩ := regular hn hu hxy he hw
  exact hu (descend hn (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) hc hk hs hu' hw' hd)

#print axioms descend
#print axioms restriction

end ThreeCubesResearch.ID.Orbit.Transfer
