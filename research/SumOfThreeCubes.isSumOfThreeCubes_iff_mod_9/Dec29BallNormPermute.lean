import Dec29BallNormPlane

/-! Determination of the permutation on the three input coordinates. -/
namespace ThreeCubesResearch.BallNorm

open ThreeCubesResearch.MapThree

theorem pair_terms {i r k : ℤ} (hi : 0 ≤ i) (hr : 0 ≤ r)
    (hl : 0 ≤ k) (hk : k ≤ i) (hs : k ≤ 2)
    (hw : 0 ≤ weight 0 0 i r k 2 0) :
    (i=1 ∧ k=0 ∧ r=0 ∧ weight 0 0 i r k 2 0=0) ∨
    (i=0 ∧ k=0 ∧ r=2 ∧ weight 0 0 i r k 2 0=0) ∨
    (i=k ∧ r=0) ∨ (i=k ∧ i≤1 ∧ r=1) := by
  unfold weight at *
  simp only [zero_mul,sub_zero] at *
  omega

theorem diff_terms {i r k : ℤ} (hr : 0 ≤ r)
    (hl : 0 ≤ k) (hk : k ≤ i)
    (hw : 0 ≤ weight 0 0 i r k 1 0) :
    (i=0 ∧ k=0 ∧ r=1 ∧ weight 0 0 i r k 1 0=0) ∨
    (i=k ∧ i≤1 ∧ r=0) := by
  unfold weight at *
  simp only [zero_mul,sub_zero] at *
  omega

abbrev Vec := Fin 3 → ZMod 3

def perm (x y z a b c : Vec) : Prop :=
  (a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=x ∧ c=z) ∨
  (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=y ∧ c=x) ∨
  (a=x ∧ b=z ∧ c=y) ∨ (a=z ∧ b=x ∧ c=y)

instance (x y z a b c : Vec) : Decidable (perm x y z a b c) := by
  unfold perm
  infer_instance

theorem permutation (d v : ZMod 3) (hd : d≠0) :
    let x : Vec := ![1,0,0]
    let y : Vec := ![0,1,0]
    let z : Vec := ![0,0,1]
    let S := x+y+z
    let P := x+y+v^2 • S-(d*v) • (x-y)
    let Q := d • (x-y) + v • S
    perm x y z (-(P+Q)) (Q-P) (S-P) := by
  revert d v
  decide

#print axioms pair_terms
#print axioms diff_terms
#print axioms permutation

end ThreeCubesResearch.BallNorm
