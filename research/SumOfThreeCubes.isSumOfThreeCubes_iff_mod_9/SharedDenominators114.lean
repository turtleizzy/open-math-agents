import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! Two inequivalent triples for the fixed target 114 can have the same arbitrarily
large reduced denominator. The construction iterates a tangent on a plane cubic. -/
namespace ThreeCubesResearch.SharedDenominators114

private def N : ℤ := -645875
private def onC (u v d : ℤ) : Prop := N*u^3+v^3=114*d^3

private theorem tangent {u v d : ℤ} (on : onC u v d) :
    onC (u*(v^3+114*d^3)) (v*(-114*d^3-N*u^3)) (d*(N*u^3-v^3)) := by
  dsimp [onC] at on ⊢
  linear_combination -(N*u^3-v^3)*(N*u^3+114*d^3)*(v^3+114*d^3)*on

private theorem iterate (k : ℕ) : ∃ u v d : ℤ, onC u v d ∧ ¬2∣u ∧ ¬2∣v ∧ ¬5∣d ∧
    ¬5∣v ∧ (2:ℤ)^(k+2)∣d := by
  induction k with
  | zero => exact ⟨-10883,603167,209748,by norm_num [onC,N],by decide,by decide,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨u,v,d,h,ou,ov,fd,fv,powd⟩ := ih
    have tw : ∀ a b c : ZMod 2, a≠0 → b≠0 →
        a*(b^3+114*c^3)≠0 ∧ b*(-114*c^3+645875*a^3)≠0 := by decide
    have fi : ∀ a b c : ZMod 5, b≠0 → c≠0 →
        c*(-645875*a^3-b^3)≠0 ∧ b*(-114*c^3+645875*a^3)≠0 := by decide +kernel
    have two := tw (u:ZMod 2) v d ((ZMod.intCast_zmod_eq_zero_iff_dvd u 2).not.mpr ou)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd v 2).not.mpr ov)
    have five := fi (u:ZMod 5) v d ((ZMod.intCast_zmod_eq_zero_iff_dvd v 5).not.mpr fv)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd d 5).not.mpr fd)
    refine ⟨_,_,_,tangent h,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,?_⟩
    · push_cast; exact two.1
    · simpa [N,sub_eq_add_neg] using two.2
    · simpa [N] using five.1
    · simpa [N,sub_eq_add_neg] using five.2
    · have hd : (2:ℤ)∣N*u^3-v^3 := ⟨57*d^3-v^3,by dsimp [onC] at h; linear_combination h⟩
      simpa [pow_succ] using mul_dvd_mul powd hd

theorem primitive_part {u v d : ℤ} (hu : u≠0) (hd : d≠0) :
    ∃ g U V D : ℤ, g≠0 ∧ 0<D ∧ u=g*U ∧ v=g*V ∧ d=g*D ∧
      ∃ i j k : ℤ, i*U+j*V+k*D=1 := by
  let h : ℤ := Int.gcd v d
  let g : ℤ := Int.gcd u h
  have gn : g≠0 := by
    intro z
    change ((Int.gcd u h:ℕ):ℤ)=0 at z
    have e : Int.gcd u h=0 := by exact_mod_cast z
    exact hu (Int.gcd_eq_zero_iff.mp e).1
  obtain ⟨U,hU⟩ := Int.gcd_dvd_left u h
  have gh : g∣h := Int.gcd_dvd_right u h
  obtain ⟨V,hV⟩ := gh.trans (Int.gcd_dvd_left v d)
  obtain ⟨D,hD⟩ := gh.trans (Int.gcd_dvd_right v d)
  let i:=Int.gcdA u h
  let j:=Int.gcdB u h*Int.gcdA v d
  let k:=Int.gcdB u h*Int.gcdB v d
  have e : i*U+j*V+k*D=1 := by
    apply mul_left_cancel₀ gn
    have a := Int.gcd_eq_gcd_ab u h
    have b := Int.gcd_eq_gcd_ab v d
    change g = _ at a
    change h = _ at b
    change u=g*U at hU
    dsimp [i,j,k]
    linear_combination -a-(Int.gcdB u h)*b-(Int.gcdA u h)*hU-
      (Int.gcdB u h)*(Int.gcdA v d)*hV-(Int.gcdB u h)*(Int.gcdB v d)*hD
  have dn : D≠0 := by intro z; exact hd (by rw [hD,z,mul_zero])
  rcases lt_or_gt_of_ne dn with neg|pos
  · exact ⟨-g,-U,-V,-D,neg_ne_zero.mpr gn,by omega,by simpa using hU,by simpa using hV,
      by simpa using hD,-i,-j,-k,by simpa using e⟩
  · exact ⟨g,U,V,D,gn,pos,hU,hV,hD,i,j,k,e⟩

/-- No prime divides the three numerators and their common denominator simultaneously. -/
def reduced (x y z d : ℤ) := ∀ p : ℕ, p.Prime → (p:ℤ)∣d → ¬((p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z)

/-- Distinct products certify inequivalence under every permutation. Each pair of triples
has exactly the same reduced denominator, and its 2-part grows without bound. -/
theorem unbounded (k : ℕ) : ∃ D x y z X Y : ℤ, 0<D ∧ (2:ℤ)^(k+2)∣D ∧
    x^3+y^3+z^3=114*D^3 ∧ X^3+Y^3+z^3=114*D^3 ∧ x*y*z≠X*Y*z ∧
    reduced x y z D ∧ reduced X Y z D := by
  obtain ⟨u,v,d,on,ou,ov,df,_,dp⟩ := iterate k
  have un : u≠0 := fun h => ou (by simp [h])
  have vn : v≠0 := fun h => ov (by simp [h])
  have dn : d≠0 := fun h => df (by simp [h])
  obtain ⟨g,U,V,D,gn,pos,hu,hv,hd,i,j,l,bez⟩ := primitive_part (v:=v) un dn
  have on' : onC U V D := by
    apply mul_left_cancel₀ (pow_ne_zero 3 gn)
    unfold onC at on
    rw [hu,hv,hd] at on
    linear_combination on
  have ug : ¬(2:ℤ)∣g := fun h => ou (hu ▸ dvd_mul_of_dvd_left h U)
  have co : IsCoprime (2:ℤ) g := (show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.2 ug
  have dd : (2:ℤ)^(k+2)∣D := co.pow_left.dvd_of_dvd_mul_left (hd ▸ dp)
  have d5 : ¬(5:ℤ)∣D := fun h => df (hd ▸ dvd_mul_of_dvd_right h g)
  have primitive {p : ℕ} (hp : p.Prime) (pd : (p:ℤ)∣D) (pu : (p:ℤ)∣U) (pv : (p:ℤ)∣V) : False := by
    have one : (p:ℤ)∣1 := bez ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right pu i)
      (dvd_mul_of_dvd_right pv j)) (dvd_mul_of_dvd_right pd l)
    exact (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).not_isUnit
      (isUnit_of_dvd_one one)
  refine ⟨D,-83*U,-42*U,V,205*U,-210*U,pos,dd,?_,?_,?_,?_,?_⟩
  · dsimp [onC,N] at on'; linear_combination on'
  · dsimp [onC,N] at on'; linear_combination on'
  · have uv : U≠0 := by intro h; exact un (by rw [hu,h,mul_zero])
    have vv : V≠0 := by intro h; exact vn (by rw [hv,h,mul_zero])
    intro bad
    apply (mul_ne_zero (mul_ne_zero (by decide : (46536:ℤ)≠0) (pow_ne_zero 2 uv)) vv)
    linear_combination bad
  · intro p hp pd ⟨pa,pb,pv⟩
    apply primitive hp pd _ pv
    rw [show U= -83*U-2*(-42*U) by ring]
    exact dvd_sub pa (dvd_mul_of_dvd_right pb 2)
  · intro p hp pd ⟨pa,pb,pv⟩
    apply primitive hp pd _ pv
    have pf : (p:ℤ)∣(-5)*U := by
      rw [show -5*U=205*U+-210*U by ring]
      exact dvd_add pa pb
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).dvd_mul.mp pf with h|h
    · have nd : p∣5 := by exact_mod_cast (dvd_neg.mp h)
      have ep : p=5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 nd
      subst p; exact False.elim (d5 pd)
    · exact h

/-- Two inequivalent primitive representations have the same prime denominator 337. -/
theorem prime_example : Nat.Prime 337 ∧
    (-3457:ℤ)^3+1106^3+3539^3=114*337^3 ∧ (-6202:ℤ)^3+(-4345)^3+6875^3=114*337^3 ∧
    (-3457:ℤ)*1106*3539≠(-6202)*(-4345)*6875 ∧
    reduced (-3457) 1106 3539 337 ∧ reduced (-6202) (-4345) 6875 337 := by
  have hp : Nat.Prime 337 := by norm_num
  have red {x y z : ℤ} (hx : ¬(337:ℤ)∣x) : reduced x y z 337 := by
    intro p pp pd hs
    have d : p∣337 := by exact_mod_cast pd
    have ep := (Nat.prime_dvd_prime_iff_eq pp hp).1 d
    subst p
    exact hx hs.1
  exact ⟨hp,by norm_num,by norm_num,by norm_num,red (by decide),red (by decide)⟩

#print axioms prime_example
#print axioms unbounded
end ThreeCubesResearch.SharedDenominators114
