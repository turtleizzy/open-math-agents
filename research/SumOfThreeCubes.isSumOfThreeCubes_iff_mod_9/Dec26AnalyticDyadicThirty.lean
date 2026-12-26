import Dec26CubicTwo
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.Dec26AnalyticDyadicThirty

def parameter (k : ℤ) := 465*k-185
def coordinate (k : ℤ) := -432450*k^3+516150*k^2-205350*k+27233
def residual (k : ℤ) := (coordinate k)^3+30

theorem seed (k : ℤ) : 95-465*coordinate k=2*(parameter k)^3 := by
  unfold parameter coordinate
  ring

theorem residue (k : ℤ) : DyadicNorm.TwoClass (residual k) ∧ ¬(2:ℤ)∣residual k := by
  have h3 : coordinate k % 3 = 2 := by unfold coordinate; omega
  have h9 : (coordinate k)^3%9=8 := by
    rcases DyadicNorm.cubic (coordinate k) with h|h|h <;> omega
  constructor
  · left
    rw [residual,Int.add_emod,h9]
    decide
  · have ho : coordinate k = 2*(-216225*k^3+258075*k^2-102675*k+13616)+1 := by
      unfold coordinate; ring
    rintro ⟨v,hv⟩
    rw [residual,ho] at hv
    ring_nf at hv
    omega

theorem cubic_relation {R : Type*} [CommRing R] (z : R) :
    (z^2+z+5)^3=(95-465*z)+(z^3+30)*(z^3+3*z^2+18*z+1) := by ring

theorem bezout {R : Type*} [CommRing R] (z : R) :
    1445=(4*z+39)*(z^3+30)+(-4*z^2-35*z+55)*(z^2+z+5) := by ring

theorem all_split_good (k : ℤ) (p : ℕ) (hp : p.Prime) (split : p%3=1)
    (hpd : (p:ℤ) ∣ residual k) : ∃ u : ZMod p, u^3=2 := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := coordinate k
  let t : ZMod p := parameter k
  have f : z^3+30=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (residual k) p).mpr hpd
    simpa [z,residual] using h
  have hseed : 95-465*z=2*t^3 := by
    have h := congrArg (fun v : ℤ => (v:ZMod p)) (seed k)
    simpa [z,t] using h
  have rel : (z^2+z+5)^3=2*t^3 := by rw [cubic_relation,f,hseed]; ring
  have nt : t≠0 := by
    intro h
    rw [h] at rel
    have h0 : z^2+z+5=0 := by simpa using rel
    have hnum : (1445:ZMod p)=0 := by rw [bezout z,f,h0]; ring
    have hnat : p∣1445 := (ZMod.natCast_eq_zero_iff 1445 p).mp hnum
    have hmul : p∣5 * 17^2 := by norm_num; exact hnat
    have pne : p ≠ 1 := hp.ne_one
    rcases hp.dvd_mul.mp hmul with h5|hs
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with h|h <;> omega
    · have h17 := hp.dvd_of_dvd_pow hs
      rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp h17 with h|h <;> omega
  exact ⟨(z^2+z+5)/t, by rw [div_pow]; exact (div_eq_iff (pow_ne_zero 3 nt)).mpr rel⟩

/-- At level 30 no rational pair at any of these signed coordinates is
integral at two, even though the ordinary three-cube level is represented. -/
theorem no_dyadic_pair (k : ℤ) (x y : ℚ)
    (e : x^3+y^3+(-(coordinate k:ℚ))^3=30) : 2∣x.den ∧ 2∣y.den := by
  have eq : x^3+y^3=(residual k:ℚ) := by
    unfold residual
    push_cast
    linear_combination e
  obtain ⟨hd,ho⟩ := residue k
  apply DyadicNorm.both_even _ hd ho eq
  intro p hp hs hp'
  exact CubicJacobi.principal_of_cube p hp hs (all_split_good k p hp hs hp')

#print axioms seed
#print axioms no_dyadic_pair

end ThreeCubesResearch.Dec26AnalyticDyadicThirty
