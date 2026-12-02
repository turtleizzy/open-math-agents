import PrescribedPrimeFactorChart
import PositiveSquarefreeClass

/-! Each chosen simple pole modulo Q occurs on a point with exact denominator Q times
a positive rough squarefree cofactor in any specified unit class. -/
namespace ThreeCubesResearch.PrescribedSquarefreeFactorChart
open PrimeDenominatorForms SquarefreeCubicParameters PrescribedPrimeFactorChart

theorem simple_root_squarefree {a b c d r : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (Q : ℕ) (pos : 0<Q)
    (lead : IsCoprime (Q:ℤ) a) (root : (Q:ℤ)∣form a b c d r 1)
    (simple : IsCoprime (slopeDerivative a b c r) (Q:ℤ))
    (w : ℤ) (unit : IsCoprime (Q:ℤ) w) (L : ℕ) :
    ∃ m u v : ℤ, (L:ℤ) < m ∧ (m:ZMod Q)=w ∧ (u:ZMod Q)=r ∧ (v:ZMod Q)=1 ∧
      IsCoprime u v ∧ form a b c d u v=Q*m ∧ Squarefree m.natAbs ∧
      ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣m := by
  obtain ⟨r',h,rm,eqn,ends,der⟩ := prepare Q hc lead root simple
  let D := slopeDerivative a b c r'
  let A := a*(Q:ℤ)^2
  let B := (3*a*r'+b)*Q
  have qnz : (Q:ℤ)≠0 := by exact_mod_cast pos.ne'
  have an : A≠0 := mul_ne_zero ha (pow_ne_zero _ qnz)
  have hI : Irreducible (polynomial A B D h) := by
    apply irred_of_nonzero an
    intro x y hy zero
    apply integer_value_ne_zero ha irr ((Q:ℤ)*x+r'*y) y hy
    rw [normalized eqn]; simpa [A,B,D] using congrArg (fun k : ℤ => (Q:ℤ)*k) zero
  obtain ⟨j,k,bz⟩ := der
  let s := j*(w-h)
  have smod : ((form A B D h s 1:ℤ):ZMod Q)=w := by
    have eq := congrArg (Int.castRingHom (ZMod Q)) bz
    simp at eq
    simp [A,B,D,s,form]
    linear_combination ((w:ZMod Q)-h)*eq
  have good : IsCoprime (Q:ℤ) (form A B D h s 1) := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime ..).mp
    rw [smod]; exact (ZMod.coe_int_isUnit_iff_isCoprime ..).mpr unit
  obtain ⟨S,T,sc,tc,cop,large,sq,rough⟩ :=
    PositiveSquarefreeClass.in_class an ends hI Q pos s 1 good L
  let U := (Q:ℤ)*S+r'*T
  have cT : IsCoprime (Q:ℤ) T := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime ..).mp
    simp [tc]
  obtain ⟨i₁,i₂,iq⟩ := cT.mul_left cop
  have uv : IsCoprime U T := ⟨i₁,i₂-i₁*r',by dsimp [U]; linear_combination iq⟩
  have gclass : ((form A B D h S T:ℤ):ZMod Q) = w := by
    simpa [form,sc,tc] using smod
  exact ⟨_,U,T,large,gclass,by simpa [U,tc] using rm,by simpa using tc,uv,
    normalized eqn S T,sq,rough⟩

theorem reduced_squarefree {n R : ℤ} (Rn : R≠0)
    (A B C E : CubicPath.Point ℤ) (ha : A 3≠0) (hc : IsCoprime (A 3) (E 3))
    (irr : Irreducible (polynomial (A 3) (B 3) (C 3) (E 3)))
    (family : ∀ u v : ℤ, CubicPath.On n (TangentPencil.atBinary A B C E u v))
    (bound : ∀ u v k : ℤ, IsCoprime u v → k∣TangentPencil.atBinary A B C E u v 3 →
      ∀ i : Fin 3, k∣TangentPencil.atBinary A B C E u v i.castSucc → k∣R)
    (Q : ℕ) (pos : 0<Q) (lead : IsCoprime (Q:ℤ) (A 3)) (QR : IsCoprime (Q:ℤ) R)
    (r : ℤ) (root : (Q:ℤ)∣form (A 3) (B 3) (C 3) (E 3) r 1)
    (simple : IsCoprime (slopeDerivative (A 3) (B 3) (C 3) r) (Q:ℤ))
    (w : ℤ) (unit : IsCoprime (Q:ℤ) w) (L : ℕ) :
    ∃ (m : ℤ) (X : Fin 3 → ℤ), (L:ℤ) < m ∧ (m:ZMod Q)=w ∧ Squarefree m.natAbs ∧
      (∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣m) ∧
      X 0^3+X 1^3+X 2^3=n*((Q:ℤ)*m)^3 ∧
      ∀ i, IsCoprime ((Q:ℤ)*m) (X i) ∧
        (X i:ZMod Q)=TangentPencil.atBinary A B C E r 1 i.castSucc := by
  obtain ⟨m,u,v,big,mc,um,vm,copr,val,sq,rough⟩ :=
    simple_root_squarefree ha hc irr Q pos lead root simple w unit (max L R.natAbs)
  let P := TangentPencil.atBinary A B C E u v
  have mR : IsCoprime m R := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp hm hr
    exact rough p hp ((Nat.le_of_dvd (Int.natAbs_pos.mpr Rn) hr).trans (le_max_right ..))
      (Int.natCast_dvd.mpr hm)
  have copR := QR.mul_left mR
  have den : P 3=(Q:ℤ)*m := val
  have eq := family u v
  change P 0^3+P 1^3+P 2^3=n*(P 3)^3 at eq
  rw [den] at eq
  have large : (L:ℤ) < m := lt_of_le_of_lt (by exact_mod_cast le_max_left L R.natAbs) big
  refine ⟨m,fun i => P i.castSucc,large,mc,sq,fun p hp hL => rough p hp (hL.trans (le_max_left ..)),eq,?_⟩
  intro i
  constructor
  · apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro t tp td tn
    have tZ : Prime (t:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using tp)
    have tD := Int.natCast_dvd.mpr td
    have tR := bound u v t copr (show (t:ℤ)∣P 3 by rw [den]; exact tD) i (Int.natCast_dvd.mpr tn)
    exact tZ.not_isUnit (copR.isUnit_of_dvd' tD tR)
  · simp [P,TangentPencil.atBinary,um,vm]

/-- A single chart suffices for every prescribed pole and every precision at a
fixed admissible target without an integral representation. -/
theorem fixed_target (n : ℤ) (admissible : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (unrepresented : ¬SumOfThreeCubes.IsSumOfThreeCubes n) :
    ∃ (A B C E : CubicPath.Point ℤ) (R : ℤ), R≠0 ∧ A 3≠0 ∧
      Irreducible (polynomial (A 3) (B 3) (C 3) (E 3)) ∧
      ∀ (Q : ℕ), 0<Q → IsCoprime (Q:ℤ) (A 3) → IsCoprime (Q:ℤ) R → ∀ r : ℤ,
      (Q:ℤ)∣form (A 3) (B 3) (C 3) (E 3) r 1 →
      IsCoprime (slopeDerivative (A 3) (B 3) (C 3) r) (Q:ℤ) →
      ∀ w : ℤ, IsCoprime (Q:ℤ) w → ∀ L : ℕ,
      ∃ (m : ℤ) (X : Fin 3 → ℤ), (L:ℤ) < m ∧ (m:ZMod Q)=w ∧ Squarefree m.natAbs ∧
        (∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣m) ∧
        X 0^3+X 1^3+X 2^3=n*((Q:ℤ)*m)^3 ∧
        ∀ i, IsCoprime ((Q:ℤ)*m) (X i) ∧
          (X i:ZMod Q)=TangentPencil.atBinary A B C E r 1 i.castSucc := by
  obtain ⟨A,B,C,E,R,Rn,ha,hc,irr,on,bound⟩ := CubicCancellation.bounded_family admissible unrepresented
  exact ⟨A,B,C,E,R,Rn,ha,irr,reduced_squarefree Rn A B C E ha hc irr on bound⟩

#print axioms fixed_target
#print axioms simple_root_squarefree
#print axioms reduced_squarefree
end ThreeCubesResearch.PrescribedSquarefreeFactorChart
