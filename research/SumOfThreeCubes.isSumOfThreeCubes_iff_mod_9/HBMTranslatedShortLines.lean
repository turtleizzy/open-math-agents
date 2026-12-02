import HBMTranslatedMinima
import HBMTranslatedLocalDensity
import PrimeDenominatorForms
import Mathlib.Data.Int.Interval

/-! Short vectors of the root lattices of an integral binary cubic. -/
namespace ThreeCubesResearch.HBMTranslatedShortLines
open Finset PrimeDenominatorForms
open HBMTranslatedMinima

def height (v : ℤ×ℤ) : ℕ := max v.1.natAbs v.2.natAbs

def coeffSize (a b c d : ℤ) : ℕ := a.natAbs+b.natAbs+c.natAbs+d.natAbs

theorem value_bound (a b c d : ℤ) (v : ℤ×ℤ) :
    (form a b c d v.1 v.2).natAbs ≤ coeffSize a b c d*height v^3 := by
  let x := v.1
  let y := v.2
  let H := height v
  have hx : x.natAbs≤H := le_max_left ..
  have hy : y.natAbs≤H := le_max_right ..
  have triangle (r s t w : ℤ) : (r+s+t+w).natAbs≤r.natAbs+s.natAbs+t.natAbs+w.natAbs :=
    (Int.natAbs_add_le ..).trans (Nat.add_le_add_right
      ((Int.natAbs_add_le ..).trans (Nat.add_le_add_right (Int.natAbs_add_le ..) _)) _)
  apply (triangle ..).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  change a.natAbs*x.natAbs^3+b.natAbs*x.natAbs^2*y.natAbs+c.natAbs*x.natAbs*y.natAbs^2+d.natAbs*y.natAbs^3≤_
  calc
    _ ≤ a.natAbs*H^3+b.natAbs*H^2*H+c.natAbs*H*H^2+d.natAbs*H^3 := by gcongr
    _ = _ := by unfold coeffSize; change _=(_+_+_+_)*H^3; ring

/-- p and r are the modulus and the canonical root representative. The
last condition excludes a vector vanishing in the reduced plane. -/
structure Witness (a b c d : ℤ) (L : ℕ×ℕ) (v : ℤ×ℤ) : Prop where
  prime : L.1.Prime
  root_lt : L.2<L.1
  root : (a:ZMod L.1)*(L.2:ZMod L.1)^3+(b:ZMod L.1)*(L.2:ZMod L.1)^2+
    (c:ZMod L.1)*(L.2:ZMod L.1)+(d:ZMod L.1)=0
  onLine : (v.1:ZMod L.1)=(L.2:ZMod L.1)*(v.2:ZMod L.1)
  y_ne : (v.2:ZMod L.1)≠0

theorem prime_dvd {a b c d : ℤ} {L : ℕ×ℕ} {v : ℤ×ℤ}
    (w : Witness a b c d L v) : L.1∣(form a b c d v.1 v.2).natAbs := by
  have e : (form a b c d v.1 v.2:ZMod L.1)=0 := by
    have root := w.root
    dsimp only [form]
    push_cast
    rw [w.onLine]
    linear_combination (v.2:ZMod L.1)^3*root
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e
  simpa using Int.natAbs_dvd_natAbs.mpr div

/-- Each vector whose nonzero cubic value has absolute value less than Q²
can occur for at most one prime root label (p,r) with p≥Q. -/
theorem short_unique {a b c d : ℤ} {L K : ℕ×ℕ} {v : ℤ×ℤ} {Q : ℕ}
    (left : Witness a b c d L v) (right : Witness a b c d K v)
    (lQ : Q≤L.1) (rQ : Q≤K.1)
    (nz : form a b c d v.1 v.2≠0) (short : (form a b c d v.1 v.2).natAbs<Q^2) : L=K := by
  obtain ⟨p,r⟩ := L
  obtain ⟨q,s⟩ := K
  dsimp at lQ rQ
  have ep : p=q := by
    by_contra h
    have cop := (Nat.coprime_primes left.prime right.prime).2 h
    have div := cop.mul_dvd_of_dvd_of_dvd (prime_dvd left) (prime_dvd right)
    have hp := Nat.le_of_dvd (Int.natAbs_pos.2 nz) div
    exact short.not_ge ((show Q^2≤p*q by rw [sq]; gcongr).trans hp)
  subst q
  let : Fact p.Prime := ⟨left.prime⟩
  have eq : (r:ZMod p)*(v.2:ZMod p)=(s:ZMod p)*(v.2:ZMod p) := left.onLine.symm.trans right.onLine
  have e := congrArg ZMod.val (mul_right_cancel₀ left.y_ne eq)
  rw [ZMod.val_natCast_of_lt left.root_lt,ZMod.val_natCast_of_lt right.root_lt] at e
  exact Prod.ext rfl e


theorem nonzero_value {a b c d x y : ℤ} (ha : a≠0)
    (irr : Irreducible (polynomial a b c d)) (hy : y≠0) : form a b c d x y≠0 := by
  intro h
  have hQ : (a:ℚ)≠0 := by exact_mod_cast ha
  have hyQ : (y:ℚ)≠0 := by exact_mod_cast hy
  have degree : (polynomial a b c d).natDegree=3 := by unfold polynomial; compute_degree!
  apply irr.not_isRoot_of_natDegree_ne_one (by omega) (x:=((x:ℚ)/y))
  have eq := congrArg (Int.castRingHom ℚ) h
  change ((form a b c d x y:ℤ):ℚ)=0 at eq
  dsimp only [form] at eq
  push_cast at eq
  simp [Polynomial.IsRoot,polynomial]
  field_simp [hyQ]
  linear_combination eq

/-- For any integer T with ||F||₁T³<Q², the small-vector labels in a dyadic
prime range inject into the square [-T,T]². The condition applies for every
T at most √Q as soon as Q is greater than ||F||₁². -/
theorem count_short {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) (v : ℕ×ℕ → ℤ×ℤ) {Q T : ℕ}
    (good : ∀ i ∈ lines,Witness a b c d i (v i))
    (lower : ∀ i ∈ lines, Q ≤ i.1) (size : coeffSize a b c d * T^3 < Q^2) :
    (lines.filter (fun i => height (v i)≤T)).card≤(2*T+1)^2 := by
  let box := Icc (-(T:ℤ)) (T:ℤ)
  let small := lines.filter (fun i => height (v i)≤T)
  have into : Set.MapsTo v (small:Set _) (box ×ˢ box:Finset (ℤ×ℤ)) := by
    intro i hi
    obtain ⟨_,bound⟩ := mem_filter.1 hi
    obtain ⟨bx,by'⟩ := max_le_iff.1 bound
    have coord {z : ℤ} (hz : z.natAbs≤T) : z∈box := by
      have abs : |z|≤(T:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast hz
      exact mem_Icc.2 (abs_le.1 abs)
    exact mem_product.2 ⟨coord bx,coord by'⟩
  have injection : Set.InjOn v (small:Set _) := by
    intro i hi j hj eq
    obtain ⟨hil,hit⟩ := mem_filter.1 hi
    obtain ⟨hjl,_⟩ := mem_filter.1 hj
    have wj : Witness a b c d j (v i) := eq.symm ▸ good j hjl
    have wi := good i hil
    have y : (v i).2≠0 := by intro z; exact wi.y_ne (by rw [z,Int.cast_zero])
    apply short_unique wi wj (lower i hil) (lower j hjl) (nonzero_value ha irr y)
    exact (value_bound a b c d (v i)).trans_lt ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hit 3)).trans_lt size)
  have bound := card_le_card_of_injOn v into injection
  have cardbox : box.card=2*T+1 := by
    rw [Int.card_Icc]
    omega
  simpa only [card_product,cardbox,←sq] using bound

/-- Reciprocal sum of minima for prime-root lattices. Any primitive witnessing
vector can be selected for each line, in particular a shortest one. -/
theorem reciprocal_short {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) (v : ℕ×ℕ → ℤ×ℤ) {Q T : ℕ}
    (good : ∀ i ∈ lines,Witness a b c d i (v i))
    (lower : ∀ i ∈ lines, Q ≤ i.1) (size : coeffSize a b c d * T^3 < Q^2) :
    ∑ i ∈ lines,1/(height (v i):ℚ)≤(lines.card:ℚ)/(T+1)+9*T := by
  apply reciprocal_minima lines _ _ T 9
  · intro j hj
    have low : j+1≤T := by omega
    have small := count_short ha irr lines v good lower
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 3)).trans_lt size)
    have cmp : (2*(j+1)+1)^2≤9*(j+1)^2 := by nlinarith
    exact_mod_cast small.trans cmp
  · intro i hi
    have w := good i hi
    have y : (v i).2≠0 := by intro z; exact w.y_ne (by rw [z,Int.cast_zero])
    exact (Int.natAbs_pos.2 y).trans_le (le_max_right ..)

#print axioms count_short
#print axioms reciprocal_short

#print axioms short_unique
end ThreeCubesResearch.HBMTranslatedShortLines
