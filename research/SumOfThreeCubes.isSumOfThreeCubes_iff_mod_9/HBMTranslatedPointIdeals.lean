import HBMTranslatedRootMultiplicity

/-! Pointwise multiplicity of regular cubic ideals dividing the norm lattice.
This estimate applies before averaging over common coordinate divisors. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPointIdeals
open scoped Classical
open Finset NumberField PrimeDenominatorForms HBMTranslatedIdealLines HBMTranslatedNormIdeal
open HBMTranslatedRegularIdeals HBMTranslatedRootMultiplicity
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "L" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 L
local notation "U" => gen a b c d

/-- There are at most τ(q)² regular ideals with the same squarefree norm q. -/
theorem fiber_card (ai : a≠0) (ideals : Finset (Ideal O)) {M Q : ℕ}
    (good : ∀ I ∈ ideals,Regular a b c d I M Q) (q : ℕ) :
    (ideals.filter (fun I => I.absNorm=q)).card≤q.divisors.card^2 := by
  let sub := ideals.filter (fun I => I.absNorm=q)
  by_cases emp : sub=∅
  · change sub.card≤_
    simp [emp]
  obtain ⟨I,hI⟩ := nonempty_iff_ne_empty.2 emp
  have get {J : Ideal O} (hj : J∈sub) : J∈ideals ∧ J.absNorm=q := mem_filter.1 hj
  obtain ⟨mem,norm⟩ := get hI
  have reg := good I mem
  have sq : Squarefree q := norm ▸ reg.squarefree
  have lead : IsUnit (a:ZMod q) := norm ▸ reg.leading
  have cond : IsUnit (RingOfIntegers.exponent U:ZMod q) := norm ▸ reg.conductor
  let : NeZero q := ⟨sq.ne_zero⟩
  let tag (i : sub) : {t : ZMod q // poly a b c d t=0} :=
    ⟨slope a b c d i.val (get i.2).2 sq lead,slope_root a b c d i.val (get i.2).2 sq ai lead⟩
  have inject : Function.Injective tag := by
    intro i j e
    apply Subtype.ext
    exact slope_injective a b c d (get i.2).2 (get j.2).2 sq lead cond (congrArg Subtype.val e)
  have ca := Nat.card_le_card_of_injective tag inject
  change sub.card≤_
  rw [←Fintype.card_coe]
  exact (Nat.card_eq_fintype_card (α:=sub)) ▸ ca.trans (root_count sq a b c d lead)

/-- At one nonzero lattice norm N, all regular ideals containing its
lattice element have total weight at most τ(N)^(l+3). -/
theorem weighted_point (ai : a≠0) (ideals : Finset (Ideal O)) {M Q : ℕ}
    (good : ∀ I ∈ ideals,Regular a b c d I M Q) (x y : ℤ)
    (nz : a^2*form a b c d x y≠0) (l : ℕ) :
    let N := (a^2*form a b c d x y).natAbs
    ∑ I ∈ ideals.filter (fun I => (a:O)*x+U*y∈I),I.absNorm.divisors.card^l ≤ N.divisors.card^(l+3) := by
  let N := (a^2*form a b c d x y).natAbs
  have npos : N≠0 := (Int.natAbs_pos.2 nz).ne'
  let sub := ideals.filter (fun I => (a:O)*x+U*y∈I)
  have reg {I : Ideal O} (hi : I∈sub) := good I (mem_filter.1 hi).1
  have into (I : Ideal O) (hi : I∈sub) : I.absNorm∈N.divisors := by
    apply Nat.mem_divisors.2
    refine ⟨?_,npos⟩
    have dv := Ideal.absNorm_dvd_norm_of_mem (mem_filter.1 hi).2
    rw [norm_linear a b c d ai] at dv
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 dv
  change (∑ I ∈ sub,I.absNorm.divisors.card^l)≤N.divisors.card^(l+3)
  rw [←sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ q ∈ N.divisors,N.divisors.card^(l+2) := by
      apply sum_le_sum
      intro q hq
      have bound := fiber_card a b c d ai sub (fun I hi => reg hi) q
      have mono := Finset.card_le_card (Nat.divisors_subset_of_dvd npos (Nat.mem_divisors.1 hq).1)
      calc
        _ = ∑ _I ∈ sub.filter (fun I => I.absNorm=q),q.divisors.card^l := by
          apply sum_congr rfl
          intro I hi
          rw [(mem_filter.1 hi).2]
        _ = (sub.filter (fun I => I.absNorm=q)).card*q.divisors.card^l := by simp
        _ ≤ q.divisors.card^2*q.divisors.card^l := Nat.mul_le_mul_right _ bound
        _ = q.divisors.card^(l+2) := by rw [pow_add,mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left mono _
    _ = _ := by simp [pow_succ,mul_comm]
#print axioms fiber_card
#print axioms weighted_point
end ThreeCubesResearch.HBMTranslatedPointIdeals
