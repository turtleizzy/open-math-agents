import UniformSeedData
import FirstPathCongruence

/-! Direct scale and direction choices at 3 for targets divisible by 9. -/
namespace ThreeCubesResearch.UniformAssembly
open CubicPath UniformProjection UniformFirstPath UniformRichmond UniformEndpoints UniformPrimeProgressions
open TangentLifts UniformFiberBezout TangentPencil

private abbrev small (x : ZMod 9) := ZMod.castHom (by decide : 3∣9) (ZMod 3) x≠0

private theorem table : ∀ (k e : ZMod 9), small e → ∃ s : ZMod 9,
    let Q := X 13 (-1) 1 k s
    small s ∧ small (H k s) ∧ small (Q 0) ∧ small (Q 3) ∧ Q 1^2=0 ∧
      (Q 3=s^18*e ∨ -Q 3=s^18*e) := by decide +kernel

private theorem finite_values {Q : Point (ZMod 9)} {e : ZMod 9} (z : Q 1^2=0)
    (d : Q 3=e ∨ -Q 3=e) : Value 0 Q e := by
  rcases d with d|d
  · refine ⟨![0,1,0,0],?_,rfl,?_⟩ <;> simp [CubicPath.mix,third,surface,z,d]
  · refine ⟨![0,-1,0,0],?_,rfl,?_⟩ <;> simp [CubicPath.mix,third,surface,z,d] <;> norm_num <;> exact d

private theorem small_int (x : ℤ) : small (x:ZMod 9) ↔ ¬(3:ℤ)∣x := by
  unfold small
  rw [map_intCast]
  exact not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd x 3)

theorem seed_of_nine {n e : ℤ} (hn : n≠0) (h9 : (9:ℤ)∣n) (he : ¬(3:ℤ)∣e) :
    Nonempty (SeedData n e) := by
  obtain ⟨k,hk⟩ := h9
  have n0 : (n:ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ⟨k,hk⟩
  let P := actual n 13 1
  let a := pair (other (omitZero 13)) P
  let Y := scale a (UniformEndpoints.refl (other (omitZero 13)) P)
  let φ := Int.castRingHom (ZMod 9)
  have ef : (φ ∘ P)=actual (0:ZMod 9) 13 1 := by
    rw [show φ ∘ P=actual (φ n) 13 (φ 1) from FirstPathCongruence.actual_map φ n 1 13]
    simp [φ,n0]
  have eD : P 3≠0 := by
    have eq := congrFun ef 3
    have val : actual (0:ZMod 9) 13 1 3=3 := by decide +kernel
    rw [val] at eq
    intro z
    exact (by decide : (0:ZMod 9)≠3) (by simpa [Function.comp_def,z] using eq)
  have en : a≠0 := by
    have eq1 := congrFun ef 1
    have eq2 := congrFun ef 2
    have val : actual (0:ZMod 9) 13 1 1+actual (0:ZMod 9) 13 1 2= -1 := by decide +kernel
    have ea : (a:ZMod 9)= -1 := by
      change ((P 1+P 2:ℤ):ZMod 9)= -1
      push_cast
      rw [←val,←eq1,←eq2]
      rfl
    exact fun z => (by decide : (0:ZMod 9)≠ -1) (by simpa [z] using ea)
  have yd : Y 3≠0 := by
    change a*UniformEndpoints.refl _ P 3≠0
    rw [reflD]
    exact mul_ne_zero en eD
  obtain ⟨s₃,st⟩ := table (k:ZMod 9) (e:ZMod 9) ((small_int e).2 he)
  refine ⟨⟨13,1,1,k,1,1,-1,Y,1,false,s₃,by decide,by decide,fun z => hn (by simpa [z] using hk),
    by decide,by decide,by decide,yd,by simpa using hk,by decide +kernel,?_,?_,Or.inl rfl,?_⟩⟩
  · funext t
    change 1*Y t=Y t
    ring
  · intro p hp _
    have nunit : ¬(p:ℤ)∣1 := fun h => hp.not_dvd_one (by exact_mod_cast h)
    exact ⟨nunit,nunit,fun h => nunit (dvd_neg.1 h)⟩
  · intro s hs
    rw [←hs] at st
    let Q := X 13 (-1:ℤ) 1 k s
    let U := X 13 (-1:ZMod 9) 1 (k:ZMod 9) (s:ZMod 9)
    have mp : reduce 9 Q=U := by
      change φ ∘ (X 13 (-1:ℤ) 1 k s)=_
      simpa [Q,U,φ] using (map_X φ 13 (-1:ℤ) 1 k s)
    obtain ⟨ss,sh,s0,sd,sq,sg⟩ := st
    have hS := (small_int s).1 ss
    have hH : ¬(3:ℤ)∣H k s := (small_int _).1 (by simpa [H] using sh)
    have nd (i : Fin 4) (h : small (U i)) : ¬(3:ℤ)∣Q i := (small_int _).1 (by
      have eq := congrFun mp i
      change small (reduce 9 Q i)
      rw [eq]
      exact h)
    have prime : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.2 (by decide)
    right
    refine ⟨?_,?_,nd 3 sd,⟨0,nd 0 s0⟩,?_⟩
    · unfold badSupport
      rw [←Int.natCast_dvd]
      simpa using (show ¬(3:ℤ)∣s*H k s from fun h => (prime.dvd_mul.1 h).elim hS hH)
    · simpa [secondFactor] using (show ¬(3:ℤ)∣s^18 from fun h => hS (prime.dvd_of_dvd_pow h))
    · rw [admitted]
      change Value (n:ZMod 9) (reduce 9 Q) (1*((secondFactor (1:ℤ) s*e:ℤ):ZMod 9))
      rw [n0,mp]
      simpa [secondFactor] using finite_values sq sg

#print axioms seed_of_nine
end ThreeCubesResearch.UniformAssembly
