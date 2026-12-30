import Dec30QCRotorPeriod

/-! Residue characters and arbitrarily large cyclic grids in any fixed coordinate. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def Free (P : Base) (m : ℕ) : Prop := ∀ i, (P.p i).Coprime m

def amp (h : Free P m) (g : G) : (ZMod m)ˣ :=
  ∏ i, (ZMod.unitOfCoprime (P.p i) (h i)) ^ g i

theorem amp_add (h : Free P m) (g a : G) :
    amp h (g+a) = amp h g * amp h a := by
  simp [amp,zpow_add,Finset.prod_mul_distrib]

theorem amp_neg (h : Free P m) (g : G) : amp h (-g) = (amp h g)⁻¹ := by
  simp [amp]

theorem amp_ax (h : Free P m) (i : I) :
    amp h (ax i 1) = ZMod.unitOfCoprime (P.p i) (h i) := by
  unfold amp ax
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem amp_up (h : Free P m) (v : V) :
    (amp h (up v) : ZMod m) = (P.prod v : ZMod m) := by
  simp [amp, Base.prod, up]

variable [NeZero m]

def ch (h : Free P m) (c : ZMod m) : X :=
  fun a => ZMod.toAddCircle ((amp h a : ZMod m) * c)

theorem ch_law (h : Free P m) (c : ZMod m) : Law P (ch h c) := by
  intro a i
  simp only [ch,amp_add,amp_ax,Units.val_mul,ZMod.coe_unitOfCoprime,← map_nsmul,
    nsmul_eq_mul]
  congr 1
  ring

theorem ch_kill (h : Free P m) (c : ZMod m) : m • ch h c = 0 := by
  ext a
  simp [ch, ← map_nsmul,nsmul_eq_mul]

theorem Base.torsion (P : Base) (a : G) (m : ℕ) :
    ∃ y : X, Law P y ∧ (2^m : ℕ) • y = 0 ∧ addOrderOf (y a) = 2^m := by
  let _ : NeZero (2^m : ℕ) := ⟨by positivity⟩
  have h : Free P (2^m) := fun i => (Nat.coprime_two_right.mpr (P.odd i)).pow_right _
  let y := ch h ((amp h a)⁻¹ : (ZMod (2^m))ˣ)
  refine ⟨y,ch_law _ _,ch_kill _ _,?_⟩
  have hz : y a = ZMod.toAddCircle ((1:ℕ) : ZMod (2^m)) := by simp [y,ch]
  rw [hz, ZMod.toAddCircle_natCast]
  simpa using AddCircle.addOrderOf_div_of_gcd_eq_one (p:=(1:ℝ))
    (n:=2^m) (m:=1) (by positivity) (by simp)

#print axioms Base.torsion
#print axioms amp_up

end
end Rotor

end ThreeCubesResearch.QC
