import CubicGapExceptionalAuxiliaryPoint
import CubicGapExceptionalGermPatch
import Mathlib.NumberTheory.Padics.RingHoms

/-! A nonsquare Hessian at the auxiliary finite place gives an open
window in actual p-adic coordinates and rules out a rational square. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalAuxiliaryLift
open CubicGapExceptionalParametrization CubicGapExceptionalContraction CubicGapExceptionalCubicCriteria

def disc {R : Type*} [CommRing R] (a b c d s t : R) :=
  (b*s+c*t)^2-(3*a*s+b*t)*(c*s+3*d*t)

theorem ne_square_padically (p : ℕ) [Fact p.Prime] (q : ℤ) (z : ℚ_[p])
    (bad : ¬IsSquare (q:ZMod p)) (near : ‖z-(q:ℚ_[p])‖<1) : ¬IsSquare z := by
  rintro ⟨w,rfl⟩
  have small : ‖w*w‖≤1 := by
    have ineq := (Padic.nonarchimedean (w*w-(q:ℚ_[p])) q).trans (max_le (le_of_lt near) (Padic.norm_int_le_one q))
    simpa using ineq
  rw [norm_mul] at small
  have hw : ‖w‖≤1 := by nlinarith [norm_nonneg w]
  let W : ℤ_[p] := ⟨w,hw⟩
  have eq₀ : W*W-(q:ℤ_[p])∈IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,←PadicInt.norm_lt_one_iff_dvd]
    exact near
  rw [←PadicInt.ker_toZMod,RingHom.mem_ker] at eq₀
  simp only [map_sub,map_mul,map_intCast,sub_eq_zero] at eq₀
  exact bad ⟨PadicInt.toZMod W,eq₀.symm⟩

theorem map_retr {R T : Type*} [CommRing R] [CommRing T] (φ : R→+*T) (a b c d k : R) (X : Fin 4→R) :
    φ ∘ retr a b c d k X=retr (φ a) (φ b) (φ c) (φ d) (φ k) (φ ∘ X) := by
  funext j; fin_cases j <;> simp [retr,move,exceptional,level,polar,invol,map_ofNat]

theorem auxiliary (a b c d k M : ℤ) (N : ℕ) (az : a≠0) (kn : k≠0) (mn : M≠0)
    (irr : Irreducible (P a b c d)) :
    ∃ p : Nat.Primes, N<p.1 ∧ ¬(p.1:ℤ)∣M ∧
    ∃ I : Fin 4→ℤ, let V := retr a b c d k I;
                     ¬IsSquare (disc (a:ZMod p.1) b c d (V 2) (V 3)) := by
  obtain ⟨p,pp,large,away,x,y,s,z,reg,ns,_⟩ := CubicGapExceptionalAuxiliaryPoint.exists_point
    a b c d k M N 1 az kn mn one_ne_zero irr
  letI : Fact p.Prime := ⟨pp⟩
  let X : Fin 4→ZMod p := ![x,y,s,1]
  let I : Fin 4→ℤ := fun i => (X i).val
  let φ := Int.castRingHom (ZMod p)
  let Z := move (a:ZMod p) b c d k (invol k X)
  have zn : Z≠0 := by simpa [Z,move,invol,X] using reg
  have base : φ ∘ I=X := by funext i; simp [φ,I]
  have image := map_retr φ a b c d k I
  rw [base] at image
  change φ ∘ retr a b c d k I=retr (a:ZMod p) b c d k X at image
  rw [retrieved (show move (a:ZMod p) b c d k X=0 from z)] at image
  have v₂ : ((retr a b c d k I 2:ℤ):ZMod p)=Z*s := congrFun image 2
  have v₃ : ((retr a b c d k I 3:ℤ):ZMod p)=Z := by simpa [Z,X] using congrFun image 3
  refine ⟨⟨p,pp⟩,large,away,I,?_⟩
  change ¬IsSquare (disc (a:ZMod p) b c d (retr a b c d k I 2:ℤ) (retr a b c d k I 3:ℤ))
  rw [v₂,v₃]
  rintro ⟨w,h⟩
  apply ns
  refine ⟨w/Z,?_⟩
  field_simp
  dsimp [disc] at h
  linear_combination h

#print axioms ne_square_padically
#print axioms auxiliary
end ThreeCubesResearch.CubicGapExceptionalAuxiliaryLift
