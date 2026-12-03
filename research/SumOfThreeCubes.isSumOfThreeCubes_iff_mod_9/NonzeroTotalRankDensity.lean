import RamifiedTotalSum

/-! Finite identities for the sign and denominator counts on nonzero integer totals. -/
namespace ThreeCubesResearch.NonzeroTotalRankDensity

/-- The two multiplicative divisors give a square and minus three times a square
as the respective residue classes of the negative sixth invariant. -/
theorem tame_invariants (u k : ℤ) :
    let m := u^6-36*u^3*k+216*k^2
    let l := u^3-27*k
    m-u^6=k*(216*k-36*u^3) ∧ m+3*(3*k)^2=l*(u^3-9*k) ∧
      u^4-24*u*k=u*(l+3*k) := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem height_coordinates (s k : ℤ) :
    let n := s^3-3*k
    (2*s)^3-27*k=9*n-s^3 ∧ (2*s)^3=((2*s)^3-27*k)+27*k := by
  dsimp
  constructor <;> ring

/-- An exact common denominator supplies three factors of its cube times `k`. -/
theorem scaled_factors (s n k d x y z : ℤ) (sm : x+y+z=d*s)
    (lev : x^3+y^3+z^3=d^3*n) (hk : s^3-n=3*k) :
    let a := d*s-x
    let b := d*s-y
    let c := d*s-z
    a+b+c=2*d*s ∧ a*b*c=d^3*k := by
  dsimp
  constructor
  · linear_combination -sm
  · have f : (x+y+z)^3-(x^3+y^3+z^3)=3*(y+z)*(x+z)*(x+y) := by ring
    have eq : d^3*s^3-d^3*n=3*(y+z)*(x+z)*(x+y) := by
      rw [sm,lev] at f
      linear_combination f
    have ea : d*s-x=y+z := by linarith
    have eb : d*s-y=x+z := by linarith
    have ec : d*s-z=x+y := by linarith
    rw [ea,eb,ec]
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination -eq+d^3*hk

/-- At each prime of an exact denominator exactly one of the three factors
receives the entire prime power in their product. -/
theorem unique_factor {p a b c : ℤ} (hp : Prime p) (sm : p∣a+b+c)
    (pr : p∣a*b*c) (primitive : ¬(p∣a ∧ p∣b ∧ p∣c)) :
    (p∣a ∧ ¬p∣b ∧ ¬p∣c) ∨ (¬p∣a ∧ p∣b ∧ ¬p∣c) ∨ (¬p∣a ∧ ¬p∣b ∧ p∣c) := by
  have ab (ha : p∣a) (hb : p∣b) : False :=
    primitive ⟨ha,hb,by simpa using dvd_sub sm (dvd_add ha hb)⟩
  have ac (ha : p∣a) (hc : p∣c) : False := by
    have h : p∣a+c+b := by convert sm using 1; ring
    exact primitive ⟨ha,by simpa using dvd_sub h (dvd_add ha hc),hc⟩
  have bc (hb : p∣b) (hc : p∣c) : False := by
    have h : p∣b+c+a := by convert sm using 1; ring
    exact primitive ⟨by simpa using dvd_sub h (dvd_add hb hc),hb,hc⟩
  rcases hp.dvd_mul.mp pr with h|hc
  · rcases hp.dvd_mul.mp h with ha|hb
    · exact Or.inl ⟨ha,ab ha,ac ha⟩
    · exact Or.inr (Or.inl ⟨fun ha => ab ha hb,hb,bc hb⟩)
  · exact Or.inr (Or.inr ⟨fun ha => ac ha hc,fun hb => bc hb hc,hc⟩)

/-- Half the signs negative and a mean Selmer size at most three leave at
least one quarter with corank one, up to the indicated finite errors. -/
theorem corank_one_count {total minus one mass signError meanError : ℤ}
    (budget : total + minus + 6*(minus-one) ≤ mass)
    (average : mass ≤ 3*total + meanError) (balance : total ≤ 2*minus + signError) :
    3*total ≤ 12*one + 7*signError + 2*meanError := by omega

end ThreeCubesResearch.NonzeroTotalRankDensity
