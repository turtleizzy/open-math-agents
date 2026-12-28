import Dec28PairDenominator

/-! At levels ±3 modulo nine, rational affine pair lifts can only return the starting triple. -/
namespace ThreeCubesResearch.PairLift

open TripleReciprocity

/-- The first three coefficients of the two cubes agree. -/
structure Jet (n X Y A B D : ℚ) : Prop where
  constant : X^3+Y^3=n*(1-D)
  linear : 3*(X^2*A+Y^2*B)=n*(1-D)
  quadratic : 3*(X*A^2+Y*B^2)=n*(1-D)

variable {n X Y A B D : ℚ}

theorem Jet.identity (h : Jet n X Y A B D) :
    n=(X+D*A)^3+(Y+D*B)^3+D^3*(n-A^3-B^3) := by
  linear_combination -h.constant - D*h.linear - D^2*h.quadratic

theorem Jet.pair (h : Jet n X Y A B D) (Z : ℚ) (e : n=A^3+B^3+Z^3) :
    n=(X+D*A)^3+(Y+D*B)^3+(D*Z)^3 := by
  linear_combination h.identity + D^3*e

theorem Jet.block {k x y : ℤ} (hu : Units x y) (hk : ¬3 ∣ k)
    (h : Jet (3*k) X Y A B D) (ex : (x:ℚ)=X+D*A) (ey : (y:ℚ)=Y+D*B) :
    D=1 := by
  refine rational hu hk X Y D h.constant ?_ ?_
  · rw [ex,ey]
    linear_combination h.constant + D/3*h.linear
  · rw [ex,ey]
    linear_combination h.constant + 2*D/3*h.linear + D^2/3*h.quadratic

theorem rigid {m x y z : ℤ} (hm : m%9=3 ∨ m%9=6)
    (e : x^3+y^3+z^3=m) (h : Jet m X Y A B D)
    (ex : (x:ℚ)=X+D*A) (ey : (y:ℚ)=Y+D*B) : D=1 ∧ X=0 ∧ Y=0 := by
  obtain ⟨ha,hb,_⟩ := hard_residues hm e
  have hu : Units x y := by
    have p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ha
    push_cast at p
    refine ⟨sub_eq_zero.mp p,?_⟩
    intro hc
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc
    omega
  obtain ⟨k,hk⟩ := show 3 ∣ m by omega
  have hh : Jet (3*k) X Y A B D := by rw [hk] at h;push_cast at h;exact h
  have hd := hh.block hu (by omega) ex ey
  subst D
  have hxy : (x:ℚ)+(y:ℚ)≠0 := by
    have nz : x+y≠0 := by omega
    exact_mod_cast nz
  have cx : X^3=(-Y)^3 := by linear_combination h.constant
  have hX : X= -Y := (Odd.strictMono_pow (by decide : Odd 3)).injective cx
  subst X
  have hc : ((x:ℚ)+(y:ℚ))*Y^2=0 := by
    rw [ex,ey]
    linear_combination h.linear/3
  have hy : Y=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc).resolve_left hxy)
  simp [hy]

theorem no_lift {m x y z : ℤ} (hm : m%9=3 ∨ m%9=6) (Z : ℚ)
    (h : Jet m X Y A B D) (e : (m:ℚ)=A^3+B^3+Z^3)
    (ex : (x:ℚ)=X+D*A) (ey : (y:ℚ)=Y+D*B) (ez : (z:ℚ)=D*Z) :
    D=1 ∧ X=0 ∧ Y=0 ∧ (x:ℚ)=A ∧ (y:ℚ)=B ∧ (z:ℚ)=Z := by
  have eq : x^3+y^3+z^3=m := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ex,ey,ez,←h.pair Z e]
  obtain ⟨rfl,rfl,rfl⟩ := rigid hm eq h ex ey
  simp_all

#print axioms Jet.identity
#print axioms Jet.pair
#print axioms rigid
#print axioms no_lift

end ThreeCubesResearch.PairLift
