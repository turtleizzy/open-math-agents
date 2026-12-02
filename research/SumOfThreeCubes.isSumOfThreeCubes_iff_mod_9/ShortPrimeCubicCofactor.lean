import SquarefreeCubicParameters
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt

/-! A fixed root modulo any prescribed prime gives an actual cubic twist
whose cofactor is at most a fixed constant times the square root of the prime. -/

namespace ThreeCubesResearch.ShortPrimeCubicCofactor

open PrimeDenominatorForms SumOfThreeCubes

theorem short_slope_of_one_lt (p : ℕ) (hp : 1 < p) (r : ZMod p) :
    ∃ u v : ℤ, v ≠ 0 ∧ u.natAbs ≤ p.sqrt ∧ v.natAbs ≤ p.sqrt ∧
      (u : ZMod p) = r * (v : ZMod p) := by
  classical
  let : NeZero p := ⟨by omega⟩
  let f (w : Fin (p.sqrt+1) × Fin (p.sqrt+1)) : ZMod p :=
    (w.1.val : ZMod p) - r * w.2.val
  have card : Fintype.card (ZMod p) <
      Fintype.card (Fin (p.sqrt+1) × Fin (p.sqrt+1)) := by
    simpa [Fintype.card_prod, pow_two] using Nat.lt_succ_sqrt' p
  obtain ⟨s,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let u : ℤ := (s.1.val : ℤ) - t.1.val
  let v : ℤ := (s.2.val : ℤ) - t.2.val
  have coord (a b : Fin (p.sqrt+1)) : ((a.val:ℤ)-b.val).natAbs ≤ p.sqrt := by
    have ha := a.isLt
    have hb := b.isLt
    omega
  have e : (u:ZMod p)=r*(v:ZMod p) := by
    dsimp [u,v]
    push_cast
    dsimp [f] at eq
    linear_combination eq
  refine ⟨u,v,?_,coord _ _,coord _ _,e⟩
  intro v0
  have e0 : (u:ZMod p)=0 := by simp [e,v0]
  have udv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e0
  have sm := Nat.sqrt_lt_self hp
  have hsmall := coord s.1 t.1
  change u.natAbs ≤ p.sqrt at hsmall
  have u0 : u=0 := by
    by_contra un
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr un) (Int.natCast_dvd.mp udv)
    omega
  apply ne
  apply Prod.ext <;> apply Fin.ext
  · dsimp [u] at u0
    omega
  · dsimp [v] at v0
    omega

theorem short_slope (p : ℕ) (hp : p.Prime) (r : ZMod p) :
    ∃ u v : ℤ, v ≠ 0 ∧ u.natAbs ≤ p.sqrt ∧ v.natAbs ≤ p.sqrt ∧
      (u : ZMod p) = r * (v : ZMod p) := short_slope_of_one_lt p hp.one_lt r

theorem height (a b c d u v : ℤ) {Z : ℕ} (hu : u.natAbs≤Z) (hv : v.natAbs≤Z) :
    (form a b c d u v).natAbs ≤ (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*Z^3 := by
  unfold form
  calc
    _ ≤ ((a*u^3).natAbs+(b*u^2*v).natAbs)+(c*u*v^2).natAbs+(d*v^3).natAbs := by
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add_right
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add_right
      exact Int.natAbs_add_le ..
    _ ≤ a.natAbs*Z^3+b.natAbs*Z^2*Z+c.natAbs*Z*Z^2+d.natAbs*Z^3 := by
      simp only [Int.natAbs_mul,Int.natAbs_pow]
      gcongr
    _ = _ := by ring

/-- An affine residue root yields a small, nonzero signed cofactor. -/
theorem short_cofactor {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {p : ℕ} (hp : p.Prime) (r : ZMod p)
    (hr : (a:ZMod p)*r^3+b*r^2+c*r+d=0) :
    ∃ u v q : ℤ, q≠0 ∧ q.natAbs≤(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*p.sqrt ∧
      form a b c d u v=(p:ℤ)*q := by
  obtain ⟨u,v,v0,hu,hv,e⟩ := short_slope p hp r
  have zero : (form a b c d u v : ZMod p)=0 := by
    simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow]
    rw [e]
    linear_combination (v:ZMod p)^3 * hr
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  have fq := SquarefreeCubicParameters.integer_value_ne_zero ha irr u v v0
  have small := height a b c d u v hu hv
  rw [hq,Int.natAbs_mul,Int.natAbs_natCast] at small
  let C := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  have s2 := Nat.sqrt_le p
  have le : C * p.sqrt^3 ≤ p*(C*p.sqrt) := by
    calc
      _ = (p.sqrt*p.sqrt)*(C*p.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ s2
  exact ⟨u,v,q,fun q0 => fq (by simp [hq,q0]),Nat.le_of_mul_le_mul_left (small.trans le) hp.pos,hq⟩

/-- For an unrepresented admissible fixed target, one irreducible cubic supplies
suitable twist representations at every one of its prime roots. -/
theorem prescribed_prime_twist (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (notRep : ¬IsSumOfThreeCubes n) :
    ∃ a b c d : ℤ, a≠0 ∧ IsCoprime a d ∧ Irreducible (polynomial a b c d) ∧
      ∀ (p : ℕ), p.Prime → ∀ r : ZMod p, (a:ZMod p)*r^3+b*r^2+c*r+d=0 →
        ∃ q : ℤ, q≠0 ∧ q.natAbs≤(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*p.sqrt ∧
          IsSumOfThreeCubes (((p:ℤ)*q)^3*n) := by
  obtain ⟨a,b,c,d,ha,hc,irr,repr⟩ := of_admissible hn notRep
  refine ⟨a,b,c,d,ha,hc,irr,fun p hp r hr => ?_⟩
  obtain ⟨u,v,q,qn,qh,eq⟩ := short_cofactor ha irr hp r hr
  exact ⟨q,qn,qh,eq ▸ repr u v⟩

#print axioms prescribed_prime_twist

end ThreeCubesResearch.ShortPrimeCubicCofactor
