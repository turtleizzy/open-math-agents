import DiagonalSeptupling
import SharedDenominatorUnitSeed
import SharedDenominators114

/-! Two inequivalent companions of the same third rational cube at 114, with a common
reduced denominator coprime to six and divisible by an arbitrarily high power of seven. -/

namespace ThreeCubesResearch.SharedDenominatorsUnit114

open DiagonalSeptupling (factor boundary maps_cubic)
open SharedDenominatorUnitSeed (m)
open SharedDenominators114 (reduced primitive_part)

private abbrev primes := ([2,3,7] : List ℕ)

private theorem ndmul {p : ℕ} (hp : Nat.Prime p) {x y : ℤ}
    (hx : ¬(p:ℤ)∣x) (hy : ¬(p:ℤ)∣y) : ¬(p:ℤ)∣x*y := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  exact fun h => (pp.dvd_mul.mp h).elim hx hy

private theorem ndpow {p : ℕ} (hp : Nat.Prime p) {x : ℤ} (hx : ¬(p:ℤ)∣x) :
    ¬(p:ℤ)∣x^3 := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  exact fun h => hx (pp.dvd_of_dvd_pow h)

private theorem iterate (k : ℕ) : ∃ u v d : ℤ, m*u^3+v^3=114*d^3 ∧
    (∀ p ∈ primes, ¬(p:ℤ)∣u ∧ ¬(p:ℤ)∣v) ∧ ¬2∣d ∧ ¬3∣d ∧ (7:ℤ)^(k+1)∣d ∧ ¬61∣v ∧ ¬61∣d := by
  induction k with
  | zero =>
    exact ⟨SharedDenominatorUnitSeed.u,SharedDenominatorUnitSeed.v,SharedDenominatorUnitSeed.d,
      SharedDenominatorUnitSeed.seed_on,by simpa using SharedDenominatorUnitSeed.seed_units⟩
  | succ k ih =>
    obtain ⟨u,v,d,on,unit,d2,d3,d7,v61,d61⟩ := ih
    let a := m*u^3
    let b := v^3
    let c := (-114:ℤ)*d^3
    let A := factor (a^2) (b*c)
    let B := factor (b^2) (c*a)
    let C := factor (c^2) (a*b)
    have primeOf {p : ℕ} (mem : p ∈ primes) : p.Prime := by
      simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> decide
    have atp (p : ℕ) (mem : p ∈ primes) :
        ¬(p:ℤ)∣A ∧ ¬(p:ℤ)∣B ∧ ((p:ℤ)∣C ↔ (p:ℤ)∣7) := by
      have hp := primeOf mem
      let : Fact p.Prime := ⟨hp⟩
      have hm : ¬(p:ℤ)∣m := by
        simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl <;> decide
      have hc : (p:ℤ)∣c := by
        simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl
        · exact dvd_mul_of_dvd_left (by decide : (2:ℤ)∣-114) _
        · exact dvd_mul_of_dvd_left (by decide : (3:ℤ)∣-114) _
        · exact dvd_mul_of_dvd_right ((dvd_pow_self (7:ℤ) (by omega : k+1≠0)).trans d7
            |>.trans (dvd_pow_self d (by decide : 3≠0))) _
      exact boundary (ndmul hp hm (ndpow hp (unit p mem).1)) (ndpow hp (unit p mem).2) hc
    have at61 : ¬(61:ℤ)∣B ∧ ¬(61:ℤ)∣C := by
      let : Fact (Nat.Prime 61) := ⟨by decide⟩
      have h := boundary (p:=61) (a:=b) (b:=c) (c:=a) (ndpow (by decide) v61)
        (ndmul (by decide) (by decide : ¬(61:ℤ)∣-114) (ndpow (by decide) d61))
        (dvd_mul_of_dvd_left (by decide : (61:ℤ)∣m) _)
      exact ⟨h.1,h.2.1⟩
    refine ⟨u*A,v*B,d*C,maps_cubic m 114 u v d on,?_,?_,?_,?_,
      ndmul (by decide) v61 at61.1,ndmul (by decide) d61 at61.2⟩
    · intro p mem
      exact ⟨ndmul (primeOf mem) (unit p mem).1 (atp p mem).1,
        ndmul (primeOf mem) (unit p mem).2 (atp p mem).2.1⟩
    · exact ndmul (by decide) d2 ((atp 2 (by decide)).2.2.not.mpr (by decide))
    · exact ndmul (by decide) d3 ((atp 3 (by decide)).2.2.not.mpr (by decide))
    · simpa [pow_succ] using mul_dvd_mul d7 ((atp 7 (by decide)).2.2.mpr (dvd_refl _))

/-- The two triples have the same third numerator. Their reduced common denominator
is coprime to six, with unbounded seven-adic valuation. -/
theorem unbounded (k : ℕ) : ∃ T Z D : ℤ, 0<D ∧ ¬2∣D ∧ ¬3∣D ∧ (7:ℤ)^(k+1)∣D ∧
    (4144*T)^3+(3055*T)^3+Z^3=114*D^3 ∧ (5551*T)^3+(-4148*T)^3+Z^3=114*D^3 ∧
    (4144*T+3055*T+Z)≠(5551*T+(-4148)*T+Z) ∧
    reduced (4144*T) (3055*T) Z D ∧ reduced (5551*T) (-4148*T) Z D := by
  obtain ⟨u,v,d,h,units,d2,d3,d7,_,d61⟩ := iterate k
  have u7 := (units 7 (by decide)).1
  have un : u≠0 := fun h => u7 (by simp [h])
  have dn : d≠0 := fun h => d2 (by simp [h])
  obtain ⟨g,T,Z,D,gn,pos,hu,hv,hd,i,j,l,bez⟩ := primitive_part (v:=v) un dn
  have on : m*T^3+Z^3=114*D^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 gn)
    rw [hu,hv,hd] at h
    linear_combination h
  have ug : ¬(7:ℤ)∣g := fun z => u7 (hu ▸ dvd_mul_of_dvd_left z T)
  have co := (show Prime (7:ℤ) by norm_num).coprime_iff_not_dvd.2 ug
  have dp : (7:ℤ)^(k+1)∣D := co.pow_left.dvd_of_dvd_mul_left (hd ▸ d7)
  have tn : T≠0 := fun h => un (by rw [hu,h,mul_zero])
  have notD {p : ℤ} (nd : ¬p∣d) : ¬p∣D := fun h => nd (hd ▸ dvd_mul_of_dvd_right h g)
  have red (a b : ℤ) (lin : ∃ c e : ℤ, c*a+e*b=61) : reduced (a*T) (b*T) Z D := by
    intro p hp pd ⟨pa,pb,pz⟩
    obtain ⟨c,e,hh⟩ := lin
    have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    have ha : (p:ℤ)∣61*T := by
      rw [show 61*T=c*(a*T)+e*(b*T) by linear_combination -T*hh]
      exact dvd_add (dvd_mul_of_dvd_right pa c) (dvd_mul_of_dvd_right pb e)
    rcases pr.dvd_mul.mp ha with pp|pt
    · have pn : p∣61 := by exact_mod_cast pp
      have ep : p=61 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 pn
      subst p; exact notD d61 pd
    · have one : (p:ℤ)∣1 := bez ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right pt i)
        (dvd_mul_of_dvd_right pz j)) (dvd_mul_of_dvd_right pd l)
      exact pr.not_isUnit (isUnit_of_dvd_one one)
  refine ⟨T,Z,D,pos,notD d2,notD d3,dp,?_,?_,?_,?_,?_⟩
  · dsimp [m] at on; linear_combination on
  · dsimp [m] at on; linear_combination on
  · intro h; exact tn (by omega)
  · exact red _ _ ⟨83509,-113277,by decide⟩
  · exact red _ _ ⟨3,4,by decide⟩

#print axioms unbounded
end ThreeCubesResearch.SharedDenominatorsUnit114
