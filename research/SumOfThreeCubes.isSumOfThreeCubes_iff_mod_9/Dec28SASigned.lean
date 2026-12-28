import Dec28SAFinite

/-!
The actual inner argument r can be any multiple of A. Allow either sign
of the prescribed square root by changing the sign of r simultaneously.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D r Y d : ℤ} {U : Vec ℤ} {M V : Eis}

theorem sc_neg_neg (U : Vec ℤ) : sc (-1) (sc (-1) U) = U := by
  apply Vec.ext <;> simp [sc]

theorem psi_neg (n C D r : ℤ) (U : Vec ℤ) :
    psi n C D (-r) (sc (-1) U) = psi n C D r U := by
  have h : sc (-r) (mul n (sc (-1) U) ⟨C,D,0⟩) = sc r (mul n U ⟨C,D,0⟩) := by
    apply Vec.ext <;> simp only [sc,mul] <;> ring
  have e : CubicBalance.L C D (-r) = CubicBalance.L C D r := by
    simp [CubicBalance.L]
  unfold psi block
  rw [h,e]

theorem row_neg (h : Row n C D r Y d M V U) :
    Row n C D (-r) Y d M V (sc (-1) U) := by
  refine ⟨?_,?_,?_,h.eq⟩
  · simpa only [B,neg_sq] using h.base
  · simpa only [G,neg_sq] using h.factor
  rw [psi_neg,h.pair]

/-- A tuple with no choice of quotient, sieve cutoff, or sign certificate as data. -/
@[ext] structure Exact (n : ℤ) where
  k : ℤ
  C : ℤ
  D : ℤ
  r : ℤ
  Y : ℤ
  d : ℤ
  U : Vec ℤ
  M : Eis
  V : Eis
  seed : Normalized n k C D U ∨ Normalized n k C D (sc (-1) U)
  multiple : A n C D ∣ r
  row : Row n C D r Y d M V U
  closed : d = ell (M*V)

def Exact.flip (w : Exact n) : Exact n where
  k := w.k
  C := w.C
  D := w.D
  r := -w.r
  Y := w.Y
  d := w.d
  U := sc (-1) w.U
  M := w.M
  V := w.V
  seed := by rw [sc_neg_neg]; exact w.seed.symm
  multiple := dvd_neg.mpr w.multiple
  row := row_neg w.row
  closed := w.closed

theorem Exact.flip_flip (w : Exact n) : w.flip.flip = w := by
  apply Exact.ext <;> simp only [flip,neg_neg,sc_neg_neg]

def Point.toExact (w : Point n) : Exact n :=
  ⟨w.k,w.C,w.D,A n w.C w.D*w.m,w.Y,w.d,w.U,w.M,w.V,
    Or.inl w.seed,dvd_mul_right ..,w.row,w.closed⟩

theorem Exact.of_normal (w : Exact n) (hs : Normalized n w.k w.C w.D w.U) :
    ∃ v : Point n, v.toExact = w := by
  obtain ⟨m,hm⟩ := w.multiple
  refine ⟨⟨w.k,m,w.C,w.D,w.Y,w.d,w.U,w.M,w.V,hs,?_,w.closed⟩,?_⟩
  · rw [← hm]
    exact w.row
  apply Exact.ext <;> simp only [Point.toExact,hm]

def signed (p : Point n × Bool) := if p.2 then p.1.toExact.flip else p.1.toExact

theorem signed_surjective (n : ℤ) : Function.Surjective (signed (n:=n)) := by
  intro w
  rcases w.seed with h | h
  · obtain ⟨v,hv⟩ := w.of_normal h
    exact ⟨(v,false),hv⟩
  obtain ⟨v,hv⟩ := w.flip.of_normal h
  exact ⟨(v,true),show v.toExact.flip = w by rw [hv,Exact.flip_flip]⟩

/-- Finiteness of all exact integral rows for a fixed level with |n| > 1.
Only the normalized split chart and divisibility by A are imposed. -/
theorem finite_exact (hn : 1 < |n|) : Finite (Exact n) := by
  have : Finite (Point n) := finite hn
  exact Finite.of_surjective _ (signed_surjective n)

theorem bound_exact (hn : 1 < |n|) :
    ∃ B : ℤ, ∀ (k C D r Y d : ℤ) (U : Vec ℤ) (M V : Eis),
      (Normalized n k C D U ∨ Normalized n k C D (sc (-1) U)) →
      A n C D ∣ r → Row n C D r Y d M V U → d = ell (M*V) →
      k + |r| + |Y| + |d| + M.norm + V.norm ≤ B := by
  have : Finite (Exact n) := finite_exact hn
  let height := fun w : Exact n => w.k + |w.r| + |w.Y| + |w.d| + w.M.norm + w.V.norm
  obtain ⟨B,hB⟩ := (Set.finite_range height).bddAbove
  refine ⟨B,?_⟩
  intro k C D r Y d U M V hs ha hr he
  exact hB (Set.mem_range_self (f:=height) ⟨k,C,D,r,Y,d,U,M,V,hs,ha,hr,he⟩)

#print axioms psi_neg
#print axioms row_neg
#print axioms signed_surjective
#print axioms finite_exact
#print axioms bound_exact

end ThreeCubesResearch.CubicBalance.SkewAlgebra
