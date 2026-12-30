import Dec30HAChordPencil
import Dec29SpliceGeometry

/-! The second denominator can be squarefree and avoid all small primes. The prime variant takes prime values as an explicit argument. -/
namespace ThreeCubesResearch.HA

open CubicPath TangentPencil PrimeDenominatorForms TangentLifts BinaryFamilies TangentAtInfinity
open SumOfThreeCubes UniformPrimeProgressions
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n R : ℤ} {P A B C D : Point ℤ}

def ChordValue (n : ℤ) (d : ℕ) : Prop :=
  ∃ (k : ℤ) (X Y : Stride.Vec), Splice.Chord n k d X Y ∧ QuadLift.Good n d Y

def LargeFactors (L d : ℕ) : Prop := L < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → L < p

variable {L d : ℕ}

theorem LargeFactors.cop (h : LargeFactors L d) {c : ℤ} (nz : c ≠ 0)
    (l : c.natAbs ≤ L) : IsCoprime (d:ℤ) c := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp dv e
  exact (h.2 p hp dv).not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) e).trans l)

theorem LargeFactors.mono (h : LargeFactors L d) {k : ℕ} (l : k ≤ L) : LargeFactors k d :=
  ⟨l.trans_lt h.1,fun p hp dv => l.trans_lt (h.2 p hp dv)⟩

theorem PlanePencil.specialize (h : PlanePencil n P A B C D R) (nz : n ≠ 0)
    (l : 3 ≤ L) (r : R.natAbs ≤ L) (s : n.natAbs ≤ L) (u : (P 3).natAbs ≤ L)
    {x y : ℤ} (prim : IsCoprime x y) (e : form (A 3) (B 3) (C 3) (D 3) x y = d)
    (k : LargeFactors L d) : ChordValue n d := by
  let W := atBinary A B C D x y
  let X : Stride.Vec := fun i => P i.castSucc
  let Y : Stride.Vec := fun i => W i.castSucc
  have w : W 3 = d := e
  have on : Stride.cube Y = n*(d:ℤ)^3 := by
    rw [←w]
    exact h.on x y
  have cop := (k.cop h.hd u).symm
  have ht : Stride.polar Y X = n*d*(P 3)^2 := by
    rw [←w]
    have t : mix n P W=0 := h.tangent x y
    change W 0*(P 0)^2+W 1*(P 1)^2+W 2*(P 2)^2=_
    unfold mix at t
    linear_combination t
  refine ⟨P 3,X,Y,⟨h.center,on,ht,cop⟩,?_,on,k.cop (by decide) (by simpa using (show 2 ≤ L by omega)),
    k.cop (by decide) (by simpa using l),k.cop nz s,?_⟩
  · rw [Int.natAbs_natCast];have := k.1;omega
  intro i
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp dv e'
  have dv' : (p:ℤ) ∣ W 3 := by rw [w];exact_mod_cast dv
  have a := h.bound x y p prim dv' i (Int.natCast_dvd.mpr e')
  exact (k.2 p hp dv).not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr h.hR) (Int.natCast_dvd.mp a)).trans r)

theorem squarefree_chord (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃ d : ℕ, LargeFactors L d ∧ Squarefree d ∧ ChordValue n d := by
  obtain ⟨P,A,B,C,D,R,h⟩ := plane_pencil ok hNI
  have nz : n ≠ 0 := by intro z;subst n;exact hNI ⟨0,0,0,by norm_num⟩
  let K := max (max L 3) (max (P 3).natAbs (max n.natAbs R.natAbs))
  obtain ⟨x,y,prim,large,sq,_,rough⟩ :=
    SquarefreeCubicPositive.at_endpoint h.ha h.cop h.irr (show 0 < (1:ℕ) by decide)
      ⟨1,0,by simp⟩ K
  let a := form (A 3) (B 3) (C 3) (D 3) x y
  let d := a.natAbs
  have pos : 0 < a := (Int.natCast_nonneg K).trans_lt large
  have eq : a=(d:ℤ) := by dsimp [d]; rw [Int.natCast_natAbs,abs_of_pos pos]
  have k : LargeFactors K d := by
    refine ⟨?_,?_⟩
    · exact_mod_cast (show (K:ℤ)<(d:ℤ) by rw [←eq];exact large)
    intro p hp dv
    by_contra! e
    exact rough p hp e (Int.natCast_dvd.mpr dv)
  exact ⟨d,k.mono (by unfold K;omega),sq,h.specialize nz (by unfold K;omega)
    (by unfold K;omega) (by unfold K;omega) (by unfold K;omega) prim eq k⟩

theorem prime_chord (pv : BinaryCubicPrimeValues) (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃ p : ℕ, L < p ∧ p.Prime ∧ ChordValue n p := by
  obtain ⟨P,A,B,C,D,R,h⟩ := plane_pencil ok hNI
  have nz : n ≠ 0 := by intro z;subst n;exact hNI ⟨0,0,0,by norm_num⟩
  let K := max (max L 3) (max (P 3).natAbs (max n.natAbs R.natAbs))
  obtain ⟨p,x,y,hp,l,e⟩ := pv _ _ _ _ h.ha h.cop h.irr K
  have k : LargeFactors K p := ⟨l,fun q hq d => (Nat.prime_dvd_prime_iff_eq hq hp).mp d ▸ l⟩
  exact ⟨p,by unfold K at l;omega,hp,h.specialize nz (by unfold K;omega) (by unfold K;omega)
    (by unfold K;omega) (by unfold K;omega) (CubicCancellation.prime_parameters hp e) e k⟩

#print axioms squarefree_chord
#print axioms prime_chord

end
end ThreeCubesResearch.HA
