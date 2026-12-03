import Mathlib

/-! Eight rotations of an infinite-order parameter suffice to keep both chord
endpoints away from the three boundary points and away from each other. -/

namespace ThreeCubesResearch.NodalTorusFiniteRotations

private theorem filter_preimage_card {I G : Type*} [Fintype I] [DecidableEq G]
    (f : I → G) (hf : Function.Injective f) (bad : Finset G) :
    (Finset.univ.filter (fun j => f j ∈ bad)).card ≤ bad.card :=
  Finset.card_le_card_of_injOn f (fun _ hj => (Finset.mem_filter.mp hj).2) hf.injOn

theorem avoid {G : Type*} [CommGroup G] (w β γ : G)
    (hw : Function.Injective (fun j : ℕ => w ^ j)) (bad : Finset G) (hb : bad.card ≤ 3) :
    ∃ j : Fin 8, β * w ^ j.val ∉ bad ∧ γ / w ^ j.val ∉ bad ∧
      β * w ^ j.val ≠ γ / w ^ j.val := by
  classical
  let A (j : Fin 8) := β * w ^ j.val
  let B (j : Fin 8) := γ / w ^ j.val
  have ha : Function.Injective A := by
    intro i j h
    exact Fin.ext (hw (mul_left_cancel h))
  have hb' : Function.Injective B := by
    intro i j h
    apply Fin.ext
    apply hw
    exact div_right_inj.mp h
  let a := Finset.univ.filter (fun j => A j ∈ bad)
  let b := Finset.univ.filter (fun j => B j ∈ bad)
  let c := Finset.univ.filter (fun j => A j = B j)
  have hc : c.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have eqpow (t : Fin 8) (ht : A t = B t) : β * w ^ (t.val * 2) = γ := by
      have hm := (eq_div_iff_mul_eq').mp ht
      simpa [A, B, pow_mul, pow_two, mul_assoc] using hm
    have he := (eqpow i (Finset.mem_filter.mp hi).2).trans
      (eqpow j (Finset.mem_filter.mp hj).2).symm
    have hh := hw (mul_left_cancel he)
    apply Fin.ext
    omega
  have h1 : a.card ≤ bad.card := filter_preimage_card A ha bad
  have h2 : b.card ≤ bad.card := filter_preimage_card B hb' bad
  have hu := Finset.card_union_le a b
  have hv := Finset.card_union_le (a ∪ b) c
  by_contra! h
  have full : (a ∪ b) ∪ c = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    by_cases hA : A j ∈ bad
    · simp [a, hA]
    by_cases hB : B j ∈ bad
    · simp [b, hB]
    have hC := h j hA hB
    simp [c, hC, A, B]
  rw [full] at hv
  norm_num at hv
  omega

#print axioms avoid

def signed {G : Type*} [CommGroup G] (e : Bool) (a : G) : G :=
  if e then a⁻¹ else a

/-- An internal raw factor is the product of its two children. Inverting
alternately and assigning the fixed chord factor to the left child realizes
the same collinearity relation at every vertex. -/
theorem raw_fork {G : Type*} [CommGroup G] (θ κ a b : G) (e : Bool) :
    (κ * signed e (a * b)) * ((θ / κ) * signed (!e) a) * signed (!e) b = θ := by
  apply Additive.ofMul.injective
  cases e <;> simp [signed, div_eq_mul_inv] <;> abel

inductive DenominatorTree
  | leaf (d : ℕ)
  | fork (d : ℕ) (left right : DenominatorTree)

namespace DenominatorTree

def denominator : DenominatorTree → ℕ
  | .leaf d | .fork d _ _ => d

def terminalProduct : DenominatorTree → ℕ
  | .leaf d => d
  | .fork _ left right => left.terminalProduct * right.terminalProduct

def forks : DenominatorTree → ℕ
  | .leaf _ => 0
  | .fork _ left right => left.forks + right.forks + 1

def shrinks (Λ : ℕ) : DenominatorTree → Prop
  | .leaf _ => True
  | .fork d left right =>
      Λ * left.denominator * right.denominator ≤ d ∧ left.shrinks Λ ∧ right.shrinks Λ

theorem product_bound (Λ : ℕ) (t : DenominatorTree) (h : t.shrinks Λ) :
    Λ ^ t.forks * t.terminalProduct ≤ t.denominator := by
  induction t with
  | leaf => simp [forks, terminalProduct, denominator]
  | fork d left right hl hr =>
    rcases h with ⟨hm, hL, hR⟩
    simp only [forks, terminalProduct, denominator, pow_succ, pow_add]
    calc
      _ = Λ * (Λ ^ left.forks * left.terminalProduct) *
        (Λ ^ right.forks * right.terminalProduct) := by ring
      _ ≤ Λ * left.denominator * right.denominator :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Λ (hl hL)) (hr hR)
      _ ≤ d := hm

end DenominatorTree

#print axioms raw_fork
#print axioms DenominatorTree.product_bound

end ThreeCubesResearch.NodalTorusFiniteRotations
