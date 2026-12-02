import SharedDenominators114
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Three different pairs of numerators complete the same third coordinate at the same
exact denominator for 114. The two-adic valuation of these denominators is unbounded. -/

namespace ThreeCubesResearch.ThreeSharedDenominators114

open SharedDenominators114 (reduced primitive_part)

def A : Fin 3 → ℤ := ![3693428, 402998, 167750]
def B : Fin 3 → ℤ := ![-3691781, 124339, 397171]
private def q : ℤ := 67372156732406211

private def step (m : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (u,v,d) := p
  (u*(v^3+114*d^3), v*(-114*d^3-m*u^3), d*(m*u^3-v^3))

private def seed : ℤ × ℤ × ℤ :=
  let m := (32050371 : ℤ)
  let (u,v,d) := step m (step m (19450559,-5030122101,983874838))
  (u/61, 21*v, 21*d)

private def onC (u v d : ℤ) := q*u^3+v^3=114*d^3

private theorem tangent {u v d : ℤ} (on : onC u v d) :
    onC (u*(v^3+114*d^3)) (v*(-114*d^3-q*u^3)) (d*(q*u^3-v^3)) := by
  dsimp only [onC] at on ⊢
  linear_combination -(q*u^3-v^3)*(q*u^3+114*d^3)*(v^3+114*d^3)*on

private instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private theorem iterate (k : ℕ) : ∃ u v d : ℤ, onC u v d ∧ ¬2∣u ∧ ¬2∣v ∧
    ¬61∣v ∧ ¬61∣d ∧ (2:ℤ)^(k+2)∣d := by
  induction k with
  | zero =>
    refine ⟨seed.1,seed.2.1,seed.2.2,?_,?_,?_,?_,?_,?_⟩
    · norm_num [seed,step,onC,q]
    all_goals decide +kernel
  | succ k ih =>
    obtain ⟨u,v,d,h,ou,ov,sv,sd,dd⟩ := ih
    have tw : ∀ a b c : ZMod 2, a≠0 → b≠0 →
        a*(b^3+114*c^3)≠0 ∧ b*(-114*c^3-q*a^3)≠0 := by decide +kernel
    have two := tw (u:ZMod 2) v d ((ZMod.intCast_zmod_eq_zero_iff_dvd u 2).not.mpr ou)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd v 2).not.mpr ov)
    have nV := (ZMod.intCast_zmod_eq_zero_iff_dvd v 61).not.mpr sv
    have nD := (ZMod.intCast_zmod_eq_zero_iff_dvd d 61).not.mpr sd
    have hq : (q : ZMod 61)=0 := by decide +kernel
    have hc : (-114 : ZMod 61)≠0 := by decide
    refine ⟨_,_,_,tangent h,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,?_⟩
    · push_cast; exact two.1
    · push_cast; exact two.2
    · push_cast
      rw [hq]
      simpa using mul_ne_zero nV (mul_ne_zero hc (pow_ne_zero 3 nD))
    · push_cast
      rw [hq]
      simpa using mul_ne_zero nD (neg_ne_zero.mpr (pow_ne_zero 3 nV))
    · have hd : (2:ℤ)∣q*u^3-v^3 := ⟨57*d^3-v^3, by unfold onC at h; linear_combination h⟩
      simpa [pow_succ] using mul_dvd_mul dd hd

/-- All three pairs share the third numerator and reduced denominator. Their total sums
are distinct, so no permutation identifies any two of the triples. -/
theorem unbounded (k : ℕ) : ∃ T Z D : ℤ, 0<D ∧ (2:ℤ)^(k+2)∣D ∧
    Function.Injective (fun i : Fin 3 => A i*T+B i*T+Z) ∧
    ∀ i : Fin 3, (A i*T)^3+(B i*T)^3+Z^3=114*D^3 ∧ reduced (A i*T) (B i*T) Z D := by
  obtain ⟨u,v,d,on,ou,_,_,sd,dd⟩ := iterate k
  have un : u≠0 := fun h => ou (by simp [h])
  have dn : d≠0 := fun h => sd (by simp [h])
  obtain ⟨g,T,Z,D,gn,pos,hu,hv,hd,i,j,l,bez⟩ := primitive_part (v:=v) un dn
  have on' : onC T Z D := by
    apply mul_left_cancel₀ (pow_ne_zero 3 gn)
    unfold onC at on
    rw [hu,hv,hd] at on
    linear_combination on
  have ug : ¬(2:ℤ)∣g := fun h => ou (hu ▸ dvd_mul_of_dvd_left h T)
  have co := (show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.2 ug
  have dp : (2:ℤ)^(k+2)∣D := co.pow_left.dvd_of_dvd_mul_left (hd ▸ dd)
  have tn : T≠0 := fun h => un (by rw [hu,h,mul_zero])
  have d61 : ¬(61:ℤ)∣D := fun h => sd (hd ▸ dvd_mul_of_dvd_right h g)
  refine ⟨T,Z,D,pos,dp,?_,?_⟩
  · have inj : Function.Injective (fun r : Fin 3 => A r+B r) := by decide +kernel
    intro r s eq
    apply inj
    apply mul_right_cancel₀ tn
    change A r*T+B r*T+Z=A s*T+B s*T+Z at eq
    linear_combination eq
  · intro r
    have eq : (A r)^3+(B r)^3=q := by fin_cases r <;> norm_num [A,B,q]
    refine ⟨?_,?_⟩
    · unfold onC at on'
      linear_combination on' + T^3*eq
    · intro p hp pd ⟨pa,pb,pz⟩
      have lin : ∃ a b : ℤ, a*A r+b*B r=61 := by
        fin_cases r
        · exact ⟨-4483,-4485,by norm_num [A,B]⟩
        · exact ⟨2552850,-8274101,by norm_num [A,B]⟩
        · exact ⟨-3175,1341,by norm_num [A,B]⟩
      obtain ⟨a,b,hab⟩ := lin
      have h61 : (p:ℤ)∣61*T := by
        rw [show 61*T=a*(A r*T)+b*(B r*T) by linear_combination -T*hab]
        exact dvd_add (dvd_mul_of_dvd_right pa a) (dvd_mul_of_dvd_right pb b)
      have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
      rcases pp.dvd_mul.mp h61 with pr|pt
      · have pr' : p∣61 := by exact_mod_cast pr
        have ep : p=61 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 pr'
        subst p; exact d61 pd
      · have one : (p:ℤ)∣1 := bez ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right pt i)
          (dvd_mul_of_dvd_right pz j)) (dvd_mul_of_dvd_right pd l)
        exact pp.not_isUnit (isUnit_of_dvd_one one)

#print axioms unbounded
end ThreeCubesResearch.ThreeSharedDenominators114
