import Dec30CBAt

/-! A prime of valuation one excludes a finite list of input cube classes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Family

variable {p : ℕ} {k b r z : ℤ}

theorem private_prime (bad : Finset ℚ) (H : ℕ) :
    ∃ p : ℕ, p.Prime ∧ H<p ∧ 3<p ∧ ∀ q ∈ bad, q≠0 → padicValRat p q=0 := by
  let e : ℚ → ℕ := fun a => a.num.natAbs+a.den
  obtain ⟨p,f,hp⟩ := Nat.exists_infinite_primes (H+bad.sup e+4)
  refine ⟨p,hp,by omega,by omega,?_⟩
  intro q i ne
  have u : q.num.natAbs+q.den ≤ bad.sup e := Finset.le_sup (f:=e) i
  have t : q.num≠0 := by simpa using ne
  have tn := Int.natAbs_ne_zero.mpr t
  have td := q.den_ne_zero
  have a : ¬(p:ℤ) ∣ q.num := by
    rw [Int.natCast_dvd]
    intro r
    have := Nat.le_of_dvd (by omega) r
    omega
  have d : ¬p ∣ q.den := by
    intro r
    have := Nat.le_of_dvd (by omega) r
    omega
  rw [padicValRat,padicValInt.eq_zero_of_not_dvd a,padicValNat.eq_zero_of_not_dvd d]
  norm_num

theorem pair_val [hp : Fact p.Prime] (lp : 3<p) (e : b=k^3-1)
    (h : (p:ℤ)^2 ∣ k-1-p) : padicValRat p (b:ℚ)=1 := by
  obtain ⟨j,hj⟩ := h
  have eq : k=1+p*(1+(p:ℤ)*j) := by linear_combination hj
  let w := 1+(p:ℤ)*j
  let c := 3*w+3*p*w^2+p^2*w^3
  have f : b=p*c := by rw [e,eq];unfold c w;ring
  have cp : ¬ (p:ℤ) ∣ c := by
    intro d
    have g : (p:ℤ) ∣ c-3 := ⟨3*j+3*w^2+p*w^3,by unfold c w;ring⟩
    have u := dvd_sub d g
    rw [sub_sub_cancel] at u
    have := Int.le_of_dvd (by decide : (0:ℤ)<3) u
    omega
  have cn : c≠0 := fun r => cp (by rw [r];simp)
  have hpp : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  rw [f,Int.cast_mul,Int.cast_natCast,padicValRat.mul hpp (by exact_mod_cast cn),
    padicValRat.self hp.out.one_lt,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd cp]
  norm_num

theorem free [Fact p.Prime] {bad : Finset ℚ}
    (h : ∀ q ∈ bad, q≠0 → padicValRat p q=0)
    (v : padicValRat p (b:ℚ)=1) (bn : b≠0) (rn : r≠0) :
    Free bad (b*r^3) (z^3) := by
  rintro q i ⟨x,hx⟩
  have e : (b:ℚ)=q*((z:ℚ)*x/r)^3 := by
    push_cast at hx
    field_simp
    linear_combination hx
  have dn : q*((z:ℚ)*x/r)^3≠0 := by rw [← e];exact_mod_cast bn
  have t := congrArg (padicValRat p) e
  rw [v,padicValRat.mul (left_ne_zero_of_mul dn) (right_ne_zero_of_mul dn),
    h q i (left_ne_zero_of_mul dn),padicValRat.pow] at t
  omega

#print axioms private_prime
#print axioms pair_val
#print axioms free
end Family

end ThreeCubesResearch.Bridge
