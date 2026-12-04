import SquareAvoidAt72
import FlexAvoidance

/-! Sixth-power twists supported on primes where the level parameter is a prescribed power. -/
namespace ThreeCubesResearch.PowerResidueSixthSupply
open Polynomial SumOfThreeCubes

def conductor (r : ℕ) : ℤ := (1-2^r)*(1-(1-2^r)^r)

private def den (N : ℕ) (H t : ℤ) : ℤ :=
  (H-t^(3*N))^N*(H-(H-t^(3*N))^(3*N))

private theorem local_choice (N : ℕ) (hN : 0<N) (H : ℤ) (hH : conductor (3*N) ∣ H)
    (p : ℕ) (hp : p.Prime) : ∃ t : ℤ, ¬(p:ℤ) ∣ den N H t := by
  let : Fact p.Prime := ⟨hp⟩
  let r := 3*N
  have good (t:ℤ) (hb : (H:ZMod p)-(t:ZMod p)^r ≠ 0)
      (hk : (H:ZMod p)-((H:ZMod p)-(t:ZMod p)^r)^r ≠ 0) :
      ¬ (p:ℤ) ∣ den N H t := by
    intro hd
    apply mul_ne_zero (pow_ne_zero N hb) hk
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simpa [den,r] using he
  by_cases hz : (H:ZMod p)=0
  · refine ⟨1,good 1 ?_ ?_⟩ <;> simp [hz]
  have cr : (((conductor r):ℤ):ZMod p) ≠ 0 := by
    intro he
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he).trans hH))
  have hn : r≠0 := by dsimp [r]; omega
  by_cases hs : (H:ZMod p)^r=(H:ZMod p)
  · have co : ((1-(2:ZMod p)^r)*(1-(1-(2:ZMod p)^r)^r))≠0 := by simpa [conductor] using cr
    have c1 : (1-(2:ZMod p)^r) ≠ 0 := left_ne_zero_of_mul co
    have c2 : (1-(1-(2:ZMod p)^r)^r) ≠ 0 := right_ne_zero_of_mul co
    have hb : (H:ZMod p)-((2*H:ℤ):ZMod p)^r=(1-2^r)*(H:ZMod p) := by
      push_cast; rw [mul_pow,hs]; ring
    exact ⟨2*H,good (2*H) (hb ▸ mul_ne_zero c1 hz) (by
      rw [hb,mul_pow,hs]
      convert mul_ne_zero c2 hz using 1; ring)⟩
  · exact ⟨0,good 0 (by simpa [zero_pow hn] using hz) (by
      simpa [zero_pow hn] using sub_ne_zero.mpr (Ne.symm hs))⟩

theorem exists_avoiding (N : ℕ) (hN : 0<N) (H : ℤ) (hH : conductor (3*N) ∣ H)
    (M : ℕ) (hM : 0<M) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(72*H)) ∧
      ∀ p : ℕ, p.Prime → p∣d → ∃ x:ℤ,(p:ℤ)∣H-x^(3*N) := by
  let f : ℤ[X] := (C H-X^(3*N))^N*(C H-(C H-X^(3*N))^(3*N))
  have ev (t:ℤ) : f.eval t = den N H t := by simp [f,den]
  obtain ⟨t,ht⟩ := FlexAvoidance.select f (2*M) (by omega) (by
    intro p hp
    obtain ⟨v,hv⟩ := local_choice N hN H hH p hp
    exact ⟨v,by rwa [ev]⟩)
  let b := H-t^(3*N)
  let a := b^N
  let d := den N H t
  have de : d = a*(H-a^3) := by
    dsimp [d,den,a,b]; rw [← pow_mul,Nat.mul_comm N 3]
  have cc : (2*M).Coprime d.natAbs := by
    have hh := Int.isCoprime_iff_nat_coprime.mp ht
    simpa only [ev,Int.natAbs_natCast,d] using hh
  have pos : 0<d.natAbs := by
    by_contra! he
    have hz : d.natAbs=0 := by omega
    rw [hz, Nat.coprime_zero_right] at cc
    omega
  have tw : IsSumOfThreeCubes (d^6*(72*H)) := de ▸ SquareAvoidAt72.twist H a
  refine ⟨d.natAbs,pos,cc.coprime_dvd_left (dvd_mul_left M 2),?_,?_⟩
  · rwa [Int.natCast_natAbs,Even.pow_abs (by decide : Even 6)]
  · intro p hp hpd
    have dd : (p:ℤ) ∣ d := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
    rw [de] at dd
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases pp.dvd_mul.mp dd with hx | hx
    · exact ⟨t,pp.dvd_of_dvd_pow (show (p:ℤ)∣b^N from hx)⟩
    · refine ⟨b,?_⟩
      simpa only [a,←pow_mul,Nat.mul_comm N 3] using hx

#print axioms exists_avoiding
end ThreeCubesResearch.PowerResidueSixthSupply
