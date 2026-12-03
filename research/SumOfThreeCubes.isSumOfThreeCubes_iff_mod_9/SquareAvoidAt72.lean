import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A sixth-power twist at 72n avoiding every prime of a prescribed modulus. -/
namespace ThreeCubesResearch.SquareAvoidAt72
open SumOfThreeCubes

/-- At odd primes through M this is −1 when n ≡ 1, and +1 otherwise. -/
private def selector (n : ℤ) (M : ℕ) := 2*(n-1)^((M+2).factorial)-1

private theorem odd_prime_row (n : ℤ) (M p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hle : p≤M) :
    let a:=selector n M
    ((a*(n-a^3):ℤ):ZMod p)≠0 := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  let v:=(n:ZMod p)-1
  have hd : p-1∣(M+2).factorial :=
    Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  have htwo : (2:ZMod p)≠0 := by
    intro h
    have hdiv : p∣2 := (ZMod.natCast_eq_zero_iff _ _).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hdiv
    have := hp.two_le
    omega
  push_cast
  by_cases hv : v=0
  · have he : (n:ZMod p)-1=0 := hv
    have hs : ((selector n M:ℤ):ZMod p)= -1 := by
      unfold selector
      push_cast
      rw [he,zero_pow (Nat.factorial_ne_zero _)]
      ring
    rw [hs]
    apply mul_ne_zero (neg_ne_zero.mpr one_ne_zero)
    rwa [show (n:ZMod p)-(-1)^3=2 by linear_combination he]
  · obtain ⟨j,hj⟩:=hd
    have he : v^((M+2).factorial)=1 := by rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hv,one_pow]
    have hs : ((selector n M:ℤ):ZMod p)=1 := by
      unfold selector
      push_cast
      change 2*v^((M+2).factorial)-1=1
      rw [he]; ring
    simpa [hs,v] using hv

private theorem twist (n a : ℤ) :
    IsSumOfThreeCubes ((a*(n-a^3))^6*(72*n)) := by
  let k:=n-a^3
  refine ⟨k^3+12*a^3*k^2+36*a^6*k+24*a^9,
    -12*a^3*k^2-36*a^6*k-24*a^9,-k^3-12*a^3*k^2-12*a^6*k,?_⟩
  dsimp [k]; ring

/-- If n−a³=2j, divide all three numerators of the unrestricted identity by four. -/
private theorem halved (a j : ℤ) :
    IsSumOfThreeCubes ((a*j)^6*(72*(a^3+2*j))) := by
  refine ⟨2*j^3+12*a^3*j^2+18*a^6*j+6*a^9,
    -12*a^3*j^2-18*a^6*j-6*a^9,-2*j^3-12*a^3*j^2-6*a^6*j,?_⟩
  ring

private theorem finish (n : ℤ) (M : ℕ) (hM : 0<M) {d : ℤ} (ho : Odd d)
    (hd : d∣selector n M*(n-(selector n M)^3)) (hw : IsSumOfThreeCubes (d^6*(72*n))) :
    ∃ D : ℕ, 0<D ∧ M.Coprime D ∧ IsSumOfThreeCubes ((D:ℤ)^6*(72*n)) := by
  have hd0 : d≠0 := by rintro rfl; simp at ho
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd0,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpm hpd
    have hz : (p:ℤ)∣d := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
    by_cases hp2 : p=2
    · subst p
      have := Int.odd_iff.mp ho
      omega
    · exact odd_prime_row n M p hp hp2 (Nat.le_of_dvd hM hpm)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hz.trans hd))
  · rwa [Int.natCast_natAbs,Even.pow_abs (by decide : Even 6)]

private theorem sign_case (n : ℤ) (M : ℕ) (hM : 0<M) (hn : 2∣n ∨ n%4=1) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(72*n)) := by
  let a:=selector n M
  have ha : Odd a := ⟨(n-1)^((M+2).factorial)-1,by dsimp [a,selector]; ring⟩
  rcases hn with ⟨q,hq⟩|hn
  · have hk : Odd (n-a^3) := by
      obtain ⟨j,hj⟩:=ha
      exact ⟨q-4*j^3-6*j^2-3*j-1,by rw [hj,hq]; ring⟩
    exact finish n M hM (ha.mul hk) (dvd_refl _) (twist n a)
  · have h2 : (2:ℤ)∣(n-1)^((M+2).factorial) :=
      (by omega : (2:ℤ)∣n-1).trans (dvd_pow_self _ (Nat.factorial_ne_zero _))
    obtain ⟨i,hi⟩:=h2
    have h4 : a=4*i-1 := by dsimp [a,selector]; rw [hi]; ring
    let j:=2*(n/4)+1-6*i+24*i^2-32*i^3
    have hnk : n=a^3+2*j := by
      have e : n=4*(n/4)+1 := by omega
      dsimp [j]; rw [h4]; linear_combination e
    have hj : Odd j := ⟨n/4-3*i+12*i^2-16*i^3,by dsimp [j]; ring⟩
    apply finish n M hM (ha.mul hj)
    · exact ⟨2,by change a*(n-a^3)=a*j*2; linear_combination a*hnk⟩
    · convert halved a j using 1; rw [← hnk]

theorem exists_avoiding (n : ℤ) (M : ℕ) (hM : 0<M) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(72*n)) := by
  by_cases h : 2∣n ∨ n%4=1
  · exact sign_case n M hM h
  · have hn : (-n)%4=1 := by omega
    obtain ⟨d,hd,hc,x,y,z,he⟩:=sign_case (-n) M hM (Or.inr hn)
    exact ⟨d,hd,hc,-x,-y,-z,by linear_combination -he⟩

#print axioms exists_avoiding
end ThreeCubesResearch.SquareAvoidAt72
