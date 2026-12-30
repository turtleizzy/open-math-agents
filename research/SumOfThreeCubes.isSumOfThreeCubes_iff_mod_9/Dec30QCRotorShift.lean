import Dec30QCRotorCore

/-! Forward shifts and prime products. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


abbrev V := I → ℕ
def up (v : V) : G := fun i => v i
def Base.prod (P : Base) (v : V) : ℕ := ∏ i, P.p i ^ v i

theorem sum_ax (g : G) : (∑ i : I, ax i (g i)) = g := by
  ext i
  rw [Finset.sum_apply]
  simp [ax, Finset.sum_pi_single]

theorem Law.ax (hx : Law P x) (i : I) (n : ℕ) (a : G) :
    x (a + Rotor.ax i n) = P.p i ^ n • x a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ax_add, ← add_assoc, hx _ i, ih, pow_succ', mul_smul]

theorem Law.up (hx : Law P x) (v : V) (a : G) :
    x (a+Rotor.up v) = P.prod v • x a := by
  suffices H : ∀ s : Finset I,
      x (a+∑ i ∈ s, Rotor.ax i (v i)) = (∏ i ∈ s, P.p i ^ v i) • x a by
    have h := H Finset.univ
    rw [show (∑ i : I, Rotor.ax i (v i)) = Rotor.up v from sum_ax (Rotor.up v)] at h
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm (Rotor.ax i _), ← add_assoc, hx.ax, ih,
      Finset.prod_insert hi, mul_smul]

theorem Law.congr (hx : Law P x) {y : X} (hy : Law P y) (hab : a ≤ b) (ha : x a = y a) :
    x b = y b := by
  let v : V := fun i => (b i - a i).toNat
  have e : b = a + Rotor.up v := by
    ext i
    simp only [Pi.add_apply, Rotor.up, v]
    have hi : a i ≤ b i := hab i
    omega
  rw [e, hx.up, hy.up, ha]

theorem Base.prod_pos (P : Base) (v : V) : 0 < P.prod v :=
  Finset.prod_pos fun i _ => pow_pos (P.prime i).pos _

theorem Base.prod_up (P : Base) (v : V) :
    Real.exp (P.w (up v)) = P.prod v := by
  simp only [w, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Real.exp_sum, up, Int.cast_natCast,
    Real.exp_nat_mul, prod, Nat.cast_prod, Nat.cast_pow]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Real.exp_log (show 0 < (P.p i : ℝ) by exact_mod_cast (P.prime i).pos)]

theorem up_add (u v : V) : up (u+v) = up u + up v := by ext; simp [up]

theorem Base.prod_add (P : Base) (u v : V) :
    P.prod (u+v) = P.prod u * P.prod v := by
  simp [prod, pow_add, Finset.prod_mul_distrib]

#print axioms Law.up
#print axioms Base.prod_up

theorem Base.prod_val (P : Base) (v : V) (i : I) :
    (P.prod v).factorization (P.p i) = v i := by
  unfold prod
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (P.prime j).ne_zero)]
  simp [Nat.Prime.factorization_pow (P.prime _), Finsupp.single_apply, P.inj.eq_iff]

theorem Base.prodinj (P : Base) : Function.Injective P.prod := by
  intro v u e
  ext i
  rw [← P.prod_val v i, e, P.prod_val]

theorem split (a b : G) : ∃ u v : V, a + up u = b + up v := by
  refine ⟨fun i => (b i - a i).toNat, fun i => (a i - b i).toNat, ?_⟩
  ext i
  simp only [Pi.add_apply, up]
  omega

theorem Base.winj (P : Base) : Function.Injective P.w := by
  intro a b e
  obtain ⟨u,v,h⟩ := split a b
  have h' := congrArg P.w h
  rw [map_add, map_add, e, add_right_inj] at h'
  have z : P.prod u = P.prod v := by
    exact_mod_cast (P.prod_up u).symm.trans ((congrArg Real.exp h').trans (P.prod_up v))
  rw [P.prodinj z] at h
  exact add_right_cancel h

#print axioms Base.winj

end
end Rotor

end ThreeCubesResearch.QC
