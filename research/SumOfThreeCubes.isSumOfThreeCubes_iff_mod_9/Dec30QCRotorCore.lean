import Mathlib

/-! Characters on the solenoid for an arbitrary family of at least three odd primes. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section


/-- The number of prime directions is the given excess plus three. -/
class Arity where
  extra : ℕ

abbrev threeSize : Arity := ⟨0⟩
abbrev sixSize : Arity := ⟨3⟩

abbrev I [ρ : Arity] := Fin (ρ.extra+3)
variable [ρ : Arity]
abbrev G := I → ℤ
abbrev T := AddCircle (1 : ℝ)
abbrev X := G → T

theorem choices (i : I) : ∃ j l : I, j ≠ i ∧ l ≠ i ∧ j ≠ l := by
  let a : I := ⟨0,by omega⟩
  let b : I := ⟨1,by omega⟩
  let c : I := ⟨2,by omega⟩
  have ab : a ≠ b := fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e)
  have ac : a ≠ c := fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e)
  have bc : b ≠ c := fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)
  by_cases ha : a = i
  · exact ⟨b,c,ha ▸ ab.symm,ha ▸ ac.symm,bc⟩
  by_cases hb : b = i
  · exact ⟨a,c,ha,hb ▸ bc.symm,ac⟩
  exact ⟨a,b,ha,hb,ab⟩

structure Base where
  p : I → ℕ
  prime : ∀ i, (p i).Prime
  odd : ∀ i, Odd (p i)
  inj : Function.Injective p

def ax (i : I) (z : ℤ) : G := Pi.single i z

def Base.w (P : Base) : G →+ ℝ where
  toFun g := ∑ i, (g i : ℝ) * Real.log (P.p i)
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]

@[simp] theorem w_ax (P : Base) (i : I) (z : ℤ) :
    P.w (ax i z) = z * Real.log (P.p i) := by
  simp [Base.w, ax, Pi.single_apply, ite_mul]

@[simp] theorem ax_zero (i : I) : ax i 0 = 0 := by simp [ax]
theorem ax_add (i : I) (r s : ℤ) : ax i (r+s) = ax i r + ax i s :=
  Pi.single_add _ _ _
theorem ax_neg (i : I) (r : ℤ) : ax i (-r) = -ax i r := Pi.single_neg _ _
theorem ax_smul (k : ℕ) (i : I) (r : ℤ) : k • ax i r = ax i (k*r) := by
  simp [ax, ← Pi.single_smul]

def sh (a : G) (x : X) : X := fun b => x (b+a)

@[simp] theorem sh_zero (x : X) : sh 0 x = x := by ext; simp [sh]
@[simp] theorem sh_sh (a b : G) (x : X) : sh a (sh b x) = sh (a+b) x := by
  ext; simp [sh, add_assoc]
@[simp] theorem sh_sub (a : G) (x y : X) : sh a (x-y) = sh a x - sh a y := rfl
@[simp] theorem sh_add (a : G) (x y : X) : sh a (x+y) = sh a x + sh a y := rfl
@[simp] theorem sh_nsmul (a : G) (m : ℕ) (x : X) : sh a (m • x) = m • sh a x := rfl

def Law (P : Base) (x : X) : Prop :=
  ∀ a i, x (a + ax i 1) = P.p i • x a

theorem Law.shift {P : Base} {x : X} (hx : Law P x) (a : G) : Law P (sh a x) := by
  intro b i
  simpa [sh, add_right_comm b] using hx (b+a) i

theorem Law.sub {P : Base} {x y : X} (hx : Law P x) (hy : Law P y) : Law P (x-y) := by
  intro b i
  simp [hx b i, hy b i, smul_sub]

def wave (P : Base) (r : ℝ) : X := fun a => ↑(r * Real.exp (P.w a))

theorem wave_law (P : Base) (r : ℝ) : Law P (wave P r) := by
  intro b i
  simp only [wave, map_add, w_ax, Int.cast_one, one_mul, Real.exp_add,
    Real.exp_log (show 0 < (P.p i : ℝ) by exact_mod_cast (P.prime i).pos),
    ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

def Special (P : Base) (x : X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ t : ℝ, m • x = wave P t

#print axioms wave_law

end
end Rotor

end ThreeCubesResearch.QC
