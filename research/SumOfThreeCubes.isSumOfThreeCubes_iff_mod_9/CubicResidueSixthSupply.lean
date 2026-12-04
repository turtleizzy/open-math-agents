import SquareAvoidAt72

/-! Sixth-power twists supported on primes where the target parameter is a cube. -/

namespace ThreeCubesResearch.CubicResidueSixthSupply
open SumOfThreeCubes

private def prod {R : Type*} [CommRing R] (h b : R) : R :=
  (-h-b^3)*(h-(-h-b^3)^3)

private def sel (h : ℤ) (M : ℕ) : ℤ :=
  let L := (M+2).factorial
  let c := (1-(prod h 0)^L)*(2*(prod h 1)^L-1)
  2^L*c+(1-2^L)*(h+1)

private theorem last_row {R : Type*} [Field R] (h : R) (ht : (2:R) ≠ 0)
    (h0 : prod h 0 = 0) (h1 : prod h 1 = 0) : prod h (-1) ≠ 0 := by
  have hn : h ≠ 0 := by rintro rfl; norm_num [prod] at h1
  have e : -(h^2)*(h^2+1)=0 := by unfold prod at h0; linear_combination h0
  have e2 := (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hn))
  intro hm
  unfold prod at h1 hm
  have he : 2*h=0 := by
    linear_combination hm-h1-8*h*e2
  exact (mul_ne_zero ht hn) he

private theorem odd_row (h : ℤ) (M p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hle : p≤M) :
    ((prod h (sel h M):ℤ):ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let L := (M+2).factorial
  have hd : p-1 ∣ L := Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  have fe (v:ZMod p) (hv:v ≠ 0) : v^L=1 := by
    obtain ⟨j,hj⟩ := hd
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hv,one_pow]
  have ht : (2:ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    have := hp.two_le
    omega
  have e : ((sel h M:ℤ):ZMod p) =
      (1-(prod (h:ZMod p) 0)^L)*(2*(prod (h:ZMod p) 1)^L-1) := by
    unfold sel prod
    push_cast
    change 2^L * _ + (1-2^L)*_ = _
    rw [fe _ ht]
    ring
  change (((-h-(sel h M)^3)*(h-(-h-(sel h M)^3)^3):ℤ):ZMod p) ≠ 0
  push_cast
  change prod (h:ZMod p) _ ≠ 0
  rw [e]
  by_cases h0 : prod (h:ZMod p) 0 = 0
  · rw [h0,zero_pow (Nat.factorial_ne_zero _)]
    by_cases h1 : prod (h:ZMod p) 1 = 0
    · simpa [h1,zero_pow (show L≠0 from Nat.factorial_ne_zero _)] using last_row (h:ZMod p) ht h0 h1
    · rw [fe _ h1]; norm_num; exact h1
  · simpa [fe _ h0] using h0

private theorem residue (h b d : ℤ) (hd : d ∣ prod h b) (p : ℕ) (hp : p.Prime)
    (hpd : p ∣ d.natAbs) : ∃ x : ℤ, (p:ℤ) ∣ h-x^3 := by
  have h1 : (p:ℤ) ∣ d := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
  have h2 := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ))
  rcases h2.dvd_mul.mp (h1.trans hd) with h3|h3
  · obtain ⟨z,hz⟩ := h3
    exact ⟨-b,-z,by linear_combination -hz⟩
  · exact ⟨-h-b^3,h3⟩

private theorem odd_division (a h r v : ℤ) (hr : h=2*r+1)
    (ha:a= -(2*r+1)-8*v^3) :
    ∃ k:ℤ, Odd k ∧ h=a^3+2*k := by
  let u := 2*r^3+3*r^2+2*r+6*h^2*v^3+48*h*v^6+128*v^9
  exact ⟨2*u+1,⟨u,by ring⟩,by dsimp only [u]; rw [ha,hr]; ring⟩

/-- Halving the three coordinates once more reaches 9h whenever h=a³+2j. -/
theorem nine_twist (a j : ℤ) : IsSumOfThreeCubes ((a*j)^6*(9*(a^3+2*j))) := by
  refine ⟨j^3+6*a^3*j^2+9*a^6*j+3*a^9,-6*a^3*j^2-9*a^6*j-3*a^9,
    -j^3-6*a^3*j^2-3*a^6*j,?_⟩
  ring

theorem exists_at_parity (h : ℤ) (M : ℕ) (hM : 0<M) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(if 2∣h then 72*h else 9*h)) ∧
      ∀ p : ℕ, p.Prime → p∣d → ∃ x:ℤ, (p:ℤ)∣h-x^3 := by
  let b := sel h M
  let a := -h-b^3
  have finish (d:ℤ) (ho:Odd d) (hd:d ∣ prod h b)
      (hw:IsSumOfThreeCubes (d^6*(if 2∣h then 72*h else 9*h))) :
      ∃ D:ℕ, 0<D ∧ M.Coprime D ∧ IsSumOfThreeCubes ((D:ℤ)^6*(if 2∣h then 72*h else 9*h)) ∧
        ∀ p:ℕ, p.Prime → p∣D → ∃ x:ℤ,(p:ℤ)∣h-x^3 := by
    have hd0 : d≠0 := by rintro rfl; simp at ho
    refine ⟨d.natAbs,Int.natAbs_pos.mpr hd0,?_,?_,residue h b d hd⟩
    · apply Nat.coprime_of_dvd
      intro p hp hpm hpd
      have hz : (p:ℤ)∣d := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
      by_cases hp2 : p=2
      · subst p; have := Int.odd_iff.mp ho; omega
      · exact odd_row h M p hp hp2 (Nat.le_of_dvd hM hpm)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hz.trans hd))
    · rwa [Int.natCast_natAbs,Even.pow_abs (by decide : Even 6)]
  obtain ⟨j,hj⟩ : (2:ℤ) ∣ 2^((M+2).factorial) := dvd_pow_self _ (Nat.factorial_ne_zero _)
  let t := j*((1-(prod h 0)^((M+2).factorial))*(2*(prod h 1)^((M+2).factorial)-1)-(h+1))
  have hb : b=h+1+2*t := by dsimp [b,sel,t]; rw [hj]; ring
  by_cases he : 2∣h
  · obtain ⟨r,hr⟩ := he
    have ha : Odd a := by
      refine ⟨-r-4*(r+t)^3-6*(r+t)^2-3*(r+t)-1,?_⟩
      dsimp only [a]; rw [hb,hr]; ring
    have hk : Odd (h-a^3) := by
      obtain ⟨i,hi⟩ := ha
      exact ⟨r-4*i^3-6*i^2-3*i-1,by rw [hr,hi]; ring⟩
    exact finish _ (ha.mul hk) (dvd_refl _) (by
      simpa only [if_pos (show (2:ℤ)∣h from ⟨r,hr⟩)] using SquareAvoidAt72.twist h a)
  · let r := h/2
    have hr : h=2*r+1 := by dsimp [r]; omega
    let v := r+t+1
    have hb2 : b=2*v := by dsimp only [v]; linear_combination hb+hr
    have ha : a = -(2*r+1)-8*v^3 := by change -h-b^3= _; rw [hb2]; linear_combination -hr
    have hao : Odd a := ⟨-r-1-4*v^3,by rw [ha]; ring⟩
    obtain ⟨k,hko,hnk⟩ := odd_division a h r v hr ha
    refine finish (a*k) (hao.mul hko) ?_ ?_
    · change a*k ∣ a*(h-a^3)
      exact ⟨2, by linear_combination a*hnk⟩
    · simpa [he,←hnk] using nine_twist a k

theorem exists_avoiding (h : ℤ) (M : ℕ) (hM : 0<M) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(72*h)) ∧
      ∀ p : ℕ, p.Prime → p∣d → ∃ x:ℤ,(p:ℤ)∣h-x^3 := by
  obtain ⟨d,hd,hc,hy,roots⟩ := exists_at_parity h M hM
  refine ⟨d,hd,hc,?_,roots⟩
  by_cases he : 2∣h
  · simpa [he] using hy
  · simp only [if_neg he] at hy
    obtain ⟨x,y,z,eq⟩ := hy
    exact ⟨2*x,2*y,2*z,by linear_combination 8*eq⟩

#print axioms exists_avoiding
end ThreeCubesResearch.CubicResidueSixthSupply
