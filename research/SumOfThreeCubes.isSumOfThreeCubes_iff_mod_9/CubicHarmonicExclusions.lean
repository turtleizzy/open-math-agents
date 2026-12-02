import SquarefreeCubicSieve
import Mathlib.Analysis.SpecificLimits.Basic

/-! Upper bounds for primitive points at exceptional primes. Small primes are
counted in the parameter progression and large primes in the whole coordinate square. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicExclusions
open Finset Polynomial PrimeDenominatorForms SquarefreeCubicGrid SquarefreeCubicSpacing
open scoped Classical

def primitiveHit (a b c d : ℤ) (M A B Y p : ℕ) :=
  (grid Y).filter fun z => let uv := point M A B Y z
    uv.1.Coprime uv.2 ∧ (p:ℤ)∣form a b c d uv.1 uv.2

theorem prime_slopes (a b c d : ℤ) (p : ℕ) [Fact p.Prime] (lead : (a:ZMod p)≠0) :
    ∃ S : Finset (ZMod p), S.card≤3 ∧ ∀ u v : ℕ, u.Coprime v →
      (p:ℤ)∣form a b c d u v → ∃r∈S, (u:ZMod p)=r*v := by
  let f : (ZMod p)[X] := C (a:ZMod p)*X^3+C (b:ZMod p)*X^2+C (c:ZMod p)*X+C (d:ZMod p)
  have dg : f.natDegree=3 := by dsimp [f]; compute_degree!
  have nz : f≠0 := by intro zero; simp [zero] at dg
  refine ⟨f.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq dg),?_⟩
  intro u v cp div
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div
  simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at eq
  have vn : (v:ZMod p)≠0 := by
    intro v0
    have un : (u:ZMod p)=0 := by simpa [v0,lead] using eq
    have dp := (ZMod.natCast_eq_zero_iff ..).mp un
    have dq := (ZMod.natCast_eq_zero_iff ..).mp v0
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,dp,dq⟩) cp
  let r := (u:ZMod p)/v
  have ru : r*v=u := div_mul_cancel₀ _ vn
  refine ⟨r,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ?_),ru.symm⟩
  simp only [IsRoot,f,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  dsimp only [r]
  field_simp
  linear_combination eq

theorem small (a b c d : ℤ) {M A B Y p : ℕ} (pp : p.Prime)
    (lead : ¬(p:ℤ)∣a) (unit : ¬p∣M) (divide : p∣Y) :
    (primitiveHit a b c d M A B Y p).card ≤ 3*(Y^2/p) := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨S,lim,rows⟩ := prime_slopes a b c d p (fun z => lead ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z))
  let col (r : ZMod p) := (grid Y).filter fun ij => (coord M A Y ij.1:ZMod p)=r*coord M B Y ij.2
  have covers : primitiveHit a b c d M A B Y p ⊆ S.biUnion col := by
    intro z hz
    obtain ⟨hg,cp,dv⟩ := mem_filter.mp hz
    obtain ⟨r,hr,eqr⟩ := rows _ _ cp dv
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hg,eqr⟩⟩
  have upper := card_biUnion_le_card_mul S col (Y^2/p) fun r _ =>
    count_root_small M A B Y p pp.pos divide ((ZMod.isUnit_iff_coprime ..).mpr
      (pp.coprime_iff_not_dvd.mpr unit).symm) r
  exact (card_le_card covers).trans (upper.trans (Nat.mul_le_mul_right _ lim))

theorem large (a b c d : ℤ) {M A B Y p : ℕ} (pp : p.Prime)
    (lead : ¬(p:ℤ)∣a) (hA : A<M) (hB : B<M) (yp : 0<Y) :
    (primitiveHit a b c d M A B Y p).card ≤ 3*(8*(M*Y)^2/p+1) := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨S,lim,rows⟩ := prime_slopes a b c d p (fun z => lead ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z))
  let col (r : ZMod p) := (box (M*Y)).filter fun z => z.1.Coprime z.2 ∧ (z.1:ZMod p)=r*z.2
  have inject : (primitiveHit a b c d M A B Y p).card ≤ (S.biUnion col).card := by
    apply card_le_card_of_injOn (point M A B Y) _ (point_injective (Nat.zero_lt_of_lt hA) A B Y).injOn
    intro z hz
    obtain ⟨hg,cp,dv⟩ := mem_filter.mp hz
    obtain ⟨r,hr,eqr⟩ := rows _ _ cp dv
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨point_mem_box hA hB hg,cp,eqr⟩⟩
  have upper := card_biUnion_le_card_mul S col (8*(M*Y)^2/p+1) fun r _ =>
    count_class (M*Y) p (Nat.mul_pos (Nat.zero_lt_of_lt hA) yp) pp.pos r
  exact inject.trans (upper.trans (Nat.mul_le_mul_right _ lim))

def primesIn (E : ℕ→Prop) (K W : ℕ) := ((Ioc K W).filter Nat.Prime).filter E

theorem mem_primesIn {E : ℕ→Prop} {K W p : ℕ} :
    p∈primesIn E K W ↔ K<p ∧ p≤W ∧ p.Prime ∧ E p := by simp [primesIn,and_assoc]

def tail (E : ℕ→Prop) (K W : ℕ) := ∑ p ∈ primesIn E K W, (1:ℝ)/p

theorem small_union (E : ℕ→Prop) (a b c d : ℤ) {M A B Y K W : ℕ}
    (lead : ∀ p∈primesIn E K W, ¬(p:ℤ)∣a) (unit : ∀ p∈primesIn E K W, ¬p∣M)
    (divide : ∀ p∈primesIn E K W, p∣Y) :
    ((((primesIn E K W).biUnion (primitiveHit a b c d M A B Y)).card:ℕ):ℝ) ≤
      3*(Y:ℝ)^2*tail E K W := by
  let S := primesIn E K W
  have each (p : ℕ) (h : p∈S) : ((primitiveHit a b c d M A B Y p).card:ℝ) ≤
      3*(Y:ℝ)^2*((1:ℝ)/p) := by
    have pp := (mem_primesIn.mp h).2.2.1
    have e := small a b c d pp (lead p h) (unit p h) (divide p h) (A:=A) (B:=B)
    have floorle := Nat.div_mul_le_self (Y^2) p
    have h' : ((primitiveHit a b c d M A B Y p).card:ℝ)*p ≤ 3*(Y:ℝ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_right p e).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 floorle)
    rw [one_div,←div_eq_mul_inv]
    exact (le_div_iff₀ (show (0:ℝ)<p by exact_mod_cast pp.pos)).mpr h'
  have all := sum_le_sum each
  rw [←mul_sum] at all
  exact le_trans (by exact_mod_cast card_biUnion_le (s:=S) (t:=primitiveHit a b c d M A B Y)) all

theorem large_union (E : ℕ→Prop) (a b c d : ℤ) {M A B Y K W : ℕ}
    (lead : ∀ p∈primesIn E K W, ¬(p:ℤ)∣a) (hA : A<M) (hB : B<M) (yp : 0<Y)
    (cut : W≤(M*Y)^2) :
    ((((primesIn E K W).biUnion (primitiveHit a b c d M A B Y)).card:ℕ):ℝ) ≤
      27*(M*Y:ℕ)^2*tail E K W := by
  let S := primesIn E K W
  have each (p : ℕ) (h : p∈S) : ((primitiveHit a b c d M A B Y p).card:ℝ) ≤
      27*((M*Y:ℕ):ℝ)^2*((1:ℝ)/p) := by
    have pp := (mem_primesIn.mp h).2.2.1
    have e := large a b c d pp (lead p h) hA hB yp
    have floorle := Nat.div_mul_le_self (8*(M*Y)^2) p
    have pl := (mem_primesIn.mp h).2.1.trans cut
    have h' : ((primitiveHit a b c d M A B Y p).card:ℝ)*p ≤ 27*((M*Y:ℕ):ℝ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_right p e).trans (by calc
        3*(8*(M*Y)^2/p+1)*p = 3*((8*(M*Y)^2/p)*p)+3*p := by ring
        _ ≤ 3*(8*(M*Y)^2)+3*((M*Y)^2) := by gcongr
        _ = 27*(M*Y)^2 := by ring)
    rw [one_div,←div_eq_mul_inv]
    exact (le_div_iff₀ (show (0:ℝ)<p by exact_mod_cast pp.pos)).mpr h'
  have all := sum_le_sum each
  rw [←mul_sum] at all
  exact le_trans (by exact_mod_cast card_biUnion_le (s:=S) (t:=primitiveHit a b c d M A B Y)) all

#print axioms small_union
#print axioms large_union
end ThreeCubesResearch.CubicHarmonicExclusions
