import Mathlib.Tactic

/-! Clearing a common twist preserves distinct rational triples. At a height
scaled by the twist, its fully divisible integral triples are exactly the
original triples at the unscaled height. -/
namespace ThreeCubesResearch.CommonTwistMultiplicity

abbrev Triple := Fin 3 → ℤ

def cubeSum (x : Triple) : ℤ := x 0^3 + x 1^3 + x 2^3

def InBox (H : ℤ) (x : Triple) : Prop := ∀ i, |x i| ≤ H

abbrev Solutions (n H : ℤ) := {x : Triple // cubeSum x = n ∧ InBox H x}

private theorem sum_scale (d : ℤ) (x : Triple) :
    cubeSum (fun i => d*x i) = d^3*cubeSum x := by
  unfold cubeSum; ring

/-- One integer multiple of all denominator coordinates produces distinct
points at its cubically scaled target in the same normalized box. -/
theorem clear_family {I : Type*} (n H D : ℤ) (nonzero : D ≠ 0)
    (P : I → Triple) (d : I → ℤ)
    (onLevel : ∀ j, cubeSum (P j) = n*(d j)^3)
    (bounded : ∀ j, InBox (H*|d j|) (P j)) (divides : ∀ j, d j ∣ D)
    (separates : ∀ j k, (∀ i, P j i*d k = P k i*d j) → j=k) :
    Nonempty (I ↪ Solutions (n*D^3) (H*|D|)) := by
  choose c hc using divides
  let U (j : I) : Solutions (n*D^3) (H*|D|) :=
    ⟨fun i => c j*P j i, by
      rw [sum_scale,onLevel,hc j]; ring, by
      intro i
      rw [abs_mul,hc j,abs_mul]
      calc
        _ ≤ |c j| * (H*|d j|) := mul_le_mul_of_nonneg_left (bounded j i) (abs_nonneg _)
        _ = _ := by ring⟩
  refine ⟨⟨U,?_⟩⟩
  intro j k equal
  apply separates j k
  intro i
  have same := congrArg (fun w : Solutions (n*D^3) (H*|D|) => w.val i) equal
  change c j*P j i = c k*P k i at same
  apply mul_left_cancel₀ nonzero
  calc
    D*(P j i*d k) = (c j*P j i)*(d j*d k) := by rw [hc j]; ring
    _ = (c k*P k i)*(d j*d k) := by rw [same]
    _ = D*(P k i*d j) := by rw [hc k]; ring

/-- Exact bijection for fully divisible triples, with the box scaled by D. -/
noncomputable def full_divisibility (n H D : ℤ) (positive : 0 < D) :
    Solutions n H ≃ {x : Solutions (n*D^3) (H*D) // ∀ i, D ∣ x.val i} := by
  let divide (x : Triple) : Triple := fun i => x i / D
  have undo (x : Triple) (div : ∀ i, D ∣ x i) (i : Fin 3) : D*divide x i=x i := by
    dsimp [divide]
    rw [mul_comm]; exact Int.ediv_mul_cancel (div i)
  refine {toFun := fun x => ⟨⟨fun i => D*x.val i,?_,?_⟩,?_⟩,
          invFun := fun w => ⟨divide w.val.val,?_,?_⟩,
          left_inv := ?_, right_inv := ?_}
  · rw [sum_scale,x.property.1,mul_comm]
  · intro i; rw [abs_mul,abs_of_pos positive,mul_comm H]
    exact mul_le_mul_of_nonneg_left (x.property.2 i) positive.le
  · intro i; exact dvd_mul_right D _
  · apply mul_left_cancel₀ (pow_ne_zero 3 positive.ne')
    rw [←sum_scale,show (fun i => D*divide w.val.val i)=w.val.val from funext (undo _ w.property)]
    rw [w.val.property.1,mul_comm]
  · intro i
    have bound := w.val.property.2 i
    rw [←undo _ w.property i,abs_mul,abs_of_pos positive] at bound
    exact le_of_mul_le_mul_left (bound.trans_eq (mul_comm H D)) positive
  · intro x; apply Subtype.ext; funext i
    dsimp [divide]; exact Int.mul_ediv_cancel_left _ positive.ne'
  · intro w; apply Subtype.ext; apply Subtype.ext; funext i
    exact undo _ w.property i

#print axioms clear_family
#print axioms full_divisibility
end ThreeCubesResearch.CommonTwistMultiplicity
