import Dec30LFIndex
import Dec30LFOptions

/-! Uniform bound on residue classes eliminated by simple marks in one direction. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


def Simple (n z : ℤ) (B : ℕ) (V : Vec) :=
  IsCoprime (B:ℤ) n ∧ IsCoprime (B:ℤ) (3*den n z (V 0) (V 1) (V 2))

theorem Simple.regular (h : Simple n z B V) : Regular B n z V := by
  refine ⟨(ZMod.coe_int_isUnit_iff_isCoprime ..).mpr h.1,?_⟩
  have e := (ZMod.coe_int_isUnit_iff_isCoprime ..).mpr h.2.of_mul_right_right
  unfold den grad quad at *
  push_cast at e
  exact e

omit [NeZero q] in
theorem Mark.root (m : Mark n C L q B V z) (h : Simple n z B V) :
    (B:ℤ)^2 ∣ dual n z (V 0) (V 1) (V 2) :=
  h.1.pow.dvd_of_dvd_mul_left m.dual_eq

theorem Index.change (h : Index B n z V X) (d : (B:ℤ) ∣ z-x) :
    Index B n x V X := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero] at d
  unfold Index at h ⊢
  rwa [←d]

/-- All triples hit by simple marks in one direction, even with differing top
divisors q, occupy at most twelve classes per prime factor of the contact modulus. -/
theorem class_bound (s : Finset Vec) (z : Vec → ℤ) (q : Vec → ℕ)
    (p : 0 < B) (f : ∀ X ∈ s, (L:ℤ)^2 ∣ cube X-n)
    (h : ∀ X ∈ s, Mark n C L (q X) B V (z X))
    (k : ∀ X ∈ s, Simple n (z X) B V)
    (u : ∀ X ∈ s, Cuts n (q X) B V (z X) X)
    (j : ∀ X ∈ s, ∀ Y ∈ s, FX.Mesh.congr B X Y → X=Y) :
    s.card ≤ 12^B.primeFactors.card := by
  apply options_bound s z p (fun X i => (k X i).2) (fun X i => (h X i).root (k X i))
  have g (X) (i : X ∈ s) : Index B n (z X) V X :=
    (((h X i).cuts_iff (k X i).regular (f X i)).mp (u X i)).2
  intro X i Y l d
  exact j X i Y l ((g X i).unique ((g Y l).change
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans d)) (k X i).regular)

#print axioms class_bound

end
end ThreeCubesResearch.LF
