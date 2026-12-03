import TotalSumGoodPlaces

/-! Exact rational, integral and local assertions on the zero-total plane at levels six times a represented prime. -/
namespace ThreeCubesResearch.SumZeroPrimeLevel
open TotalSumSpectralStrip TotalSumLocalSeeds

theorem rational_mark (a b : ℚ) (ha : a≠0) (hb : b≠0) :
    ∃ x y z : ℚ, x+y+z=0 ∧ x^3+y^3+z^3=6*(a^3+2*b^3) := by
  refine ⟨-a^2/b,-2*b^2/a,a^2/b+2*b^2/a,by ring,?_⟩
  field_simp
  ring

private theorem bounded_factor {a : ℤ} (d : a∣2) : -2≤a ∧ a≤2 := by
  have u := Int.le_of_dvd (by decide : (0:ℤ)<2) d
  have l := Int.le_of_dvd (by decide : (0:ℤ)<2) (neg_dvd.mpr d)
  omega

private theorem coordinate {x y z p : ℤ} (s : x+y+z=0)
    (prod : x*y*z=2*p) (hp : 4<p) (dz : p∣z) : False := by
  obtain ⟨k,hk⟩ := dz
  have e : x*y*k=2 := mul_right_cancel₀ (by omega : p≠0) (by linear_combination prod-x*y*hk)
  have bx := bounded_factor (show x∣2 from ⟨y*k,by linear_combination -e⟩)
  have by' := bounded_factor (show y∣2 from ⟨x*k,by linear_combination -e⟩)
  have zn : z≠0 := by rintro rfl;simp at prod;omega
  rcases lt_or_gt_of_ne zn with neg|pos
  · have := Int.le_of_dvd (by omega : 0 < -z) (dvd_neg.mpr (show p∣z from ⟨k,hk⟩))
    omega
  · have := Int.le_of_dvd pos (show p∣z from ⟨k,hk⟩)
    omega

theorem no_integer_mark {p : ℕ} (pr : p.Prime) (hp : 4<p) :
    ¬∃ x y z : ℤ, x+y+z=0 ∧ x^3+y^3+z^3=6*p := by
  rintro ⟨x,y,z,s,c⟩
  have prod : x*y*z=2*p := by
    have eq : x^3+y^3+z^3=3*x*y*z := by
      linear_combination (x^2+y^2+z^2-x*y-y*z-z*x)*s
    linarith
  have pp := (Nat.prime_iff_prime_int.mp pr)
  have div : (p:ℤ)∣x*y*z := prod ▸ dvd_mul_left _ _
  rcases pp.dvd_mul.mp div with d|d
  · rcases pp.dvd_mul.mp d with d|d
    · exact coordinate (x:=y) (y:=z) (z:=x) (by linarith) (by linear_combination prod) (by exact_mod_cast hp) d
    · exact coordinate (x:=x) (y:=z) (z:=y) (by linarith) (by linear_combination prod) (by exact_mod_cast hp) d
  · exact coordinate s prod (by exact_mod_cast hp) d

private theorem unit_at {l q : ℕ} [Fact l.Prime] (qp : q.Prime) (ltq : l<q)
    {a v : ℤ} (e : (q:ℤ)=a^3+2*(63*v)^3) (h : (63:ZMod l)=0) :
    (a:ZMod l)≠0 := by
  intro az
  have eq := congrArg (fun x : ℤ => (x : ZMod l)) e
  push_cast at eq
  rw [az,h] at eq
  have qz : (q:ZMod l)=0 := by simpa using eq
  have dl := (Nat.dvd_prime qp).mp ((ZMod.natCast_eq_zero_iff q l).mp qz)
  have lp : l.Prime := Fact.out
  exact lp.ne_one (dl.resolve_right (by omega))

private theorem loc2 (q : ℕ) :
    ∃ x y : ℤ_[2], cubic 0 x y=(6*q:ℤ) := by
  apply TotalSumGoodPlaces.lift 0 (6*q) (by decide)
  simpa [show (6:ZMod 2)=0 by decide] using uniform_small.1 (0:ZMod 2)

private theorem loc3 {q : ℕ} (qp : q.Prime) (hq : 7<q) {a v : ℤ} (e : (q:ℤ)=a^3+2*(63*v)^3) :
    ∃ x y : ℤ_[3], cubic 0 x y=(6*q:ℤ) := by
  have au := unit_at (l:=3) qp (by omega) e (by decide)
  have val : (-a)^3+(-a)^3+(2*a)^3-6*q=81*(-37044*v^3) := by linear_combination -6*e
  have slope : (((-a+2*a)*(-a):ℤ):ZMod 3)≠0 := by
    rw [show -a+2*a=a by ring];push_cast;exact mul_ne_zero au (neg_ne_zero.mpr au)
  obtain ⟨y,yy⟩ := unit_lift (-a) (-a) (2*a) (6*q) (-37044*v^3) (-a) val (by ring) slope
  rw [show -a+-a+2*a=0 by ring] at yy
  exact ⟨(-a:ℤ),y,by simpa using yy⟩

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem loc5 (q : ℕ) :
    ∃ x y : ℤ_[5], cubic 0 x y=(6*q:ℤ) := by
  apply TotalSumGoodPlaces.lift 0 (6*q) (by decide)
  simpa using uniform_small.2.1 ((6*q:ℤ):ZMod 5)

private theorem loc7 {q : ℕ} (qp : q.Prime) (hq : 7<q) {a v : ℤ} (e : (q:ℤ)=a^3+2*(63*v)^3) :
    ∃ x y : ℤ_[7], cubic 0 x y=(6*q:ℤ) := by
  have au := unit_at (l:=7) qp hq e (by decide)
  apply TotalSumGoodPlaces.lift 0 (6*q) (by decide)
  have eq := congrArg (fun x : ℤ => (x : ZMod 7)) e
  push_cast at eq
  simp only [show (63:ZMod 7)=0 by decide,zero_mul,zero_pow (by decide : 3≠0),mul_zero,add_zero] at eq
  refine ⟨-(a:ZMod 7),-(a:ZMod 7),?_,Or.inl ?_⟩
  · simp only [cubic,Int.cast_zero,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,eq];ring
  · simp only [Int.cast_zero,sub_neg_eq_add,neg_sq]
    intro eq'
    exact (mul_ne_zero (by decide : (3:ZMod 7)≠0) (pow_ne_zero 2 au)) (by linear_combination -eq')

theorem locally_integral {q : ℕ} (qp : q.Prime) (hq : 7<q) {a v : ℤ}
    (e : (q:ℤ)=a^3+2*(63*v)^3) (p : ℕ) [Fact p.Prime] :
    ∃ x y z : ℤ_[p], x+y+z=0 ∧ x^3+y^3+z^3=(6*q:ℤ) := by
  suffices h : ∃ x y : ℤ_[p], cubic 0 x y=(6*q:ℤ) by
    obtain ⟨x,y,c⟩ := h
    exact ⟨x,y,0-x-y,by ring,c⟩
  by_cases big : 11≤p
  · simpa using TotalSumGoodPlaces.padic big 0 (6*q)
  have pp : p.Prime := Fact.out
  have list : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> tauto
  rcases list with rfl|rfl|rfl|rfl
  · exact loc2 q
  · exact loc3 qp hq e
  · exact loc5 q
  · exact loc7 qp hq e

end ThreeCubesResearch.SumZeroPrimeLevel
#print axioms ThreeCubesResearch.SumZeroPrimeLevel.rational_mark
#print axioms ThreeCubesResearch.SumZeroPrimeLevel.no_integer_mark
#print axioms ThreeCubesResearch.SumZeroPrimeLevel.locally_integral
