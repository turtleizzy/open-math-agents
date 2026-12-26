import SylvesterIntegralCoordinate

/-! Prime-coordinate progressions on every admissible target.  The sieve
and the theorem producing rational rank are external to this calculation. -/

namespace ThreeCubesResearch.PrimeCoordinateSelection
open SylvesterIntegralCoordinate

private def sgn (a : Bool) : ℤ := if a then 1 else -1
private def c (e : Bool) : ℤ := if e then 1 else 2

private def nine (e : Bool) (w : ℤ) : Prop :=
  w%9 = (7*c e^3)%9 ∨ w%9 = (8*c e^3)%9
deriving Decidable

private def seven (w : ℤ) : Prop := w%7 ≠ 0 ∧ w%7 ≠ 3 ∧ w%7 ≠ 4
deriving Decidable

private def two (e : Bool) (w : ℤ) : Prop :=
  w%(2*c e^3) = c e^3
deriving Decidable

private theorem mod9 : ∀ i : Fin 9, ∀ e : Bool, i.val ≠ 4 → i.val ≠ 5 →
    ∃ a b : Bool, nine e (sgn a * i.val + (sgn b)^3) := by decide +kernel

private theorem mod7 : ∀ i : Fin 7, ∃ t : Bool,
    seven (i.val + (sgn t)^3) := by decide +kernel

private theorem mod16 : ∀ i : Fin 16, ∀ e : Bool,
    (e = true ↔ i.val%2 = 0) → ∃ v : Fin 16, v.val%2=1 ∧
      two e (i.val+(v.val:ℤ)^3) := by decide +kernel

private theorem combine {e : Bool} {m : ℤ} (h : two e m) (j : nine e m) (l : seven m) :
    ∃ D : ℤ, m=c e^3*D ∧ Good D := by
  unfold two at h
  unfold seven at l
  unfold nine at j
  refine ⟨m/(c e^3), ?_⟩
  cases e <;> norm_num [c,Good] at * <;> omega

theorem select (n : ℤ) (h4 : n%9 ≠ 4) (h5 : n%9 ≠ 5) :
    ∃ s a b : ℤ, (s=1 ∨ s= -1) ∧ (a=1 ∨ a=2) ∧
      (a=1 ↔ n%2=0) ∧ b%2=1 ∧ b%3≠0 ∧ b%7≠0 ∧
      ∀ k : ℤ, ∃ D : ℤ, s*n + (1008*k+b)^3 = a^3 * D ∧ Good D := by
  let e : Bool := decide (n%2=0)
  have he : e = true ↔ n%2=0 := by simp [e]
  let i : Fin 9 := ⟨(n%9).toNat,by omega⟩
  have hi : (i.val:ℤ) = n%9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  obtain ⟨a,b,h9⟩ := mod9 i e (by omega) (by omega)
  have hs : sgn a=1 ∨ sgn a= -1 := by cases a <;> decide
  let j : Fin 7 := ⟨(sgn a*n%7).toNat,by omega⟩
  have hj : (j.val:ℤ) = sgn a*n%7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  obtain ⟨t,h7⟩ := mod7 j
  let l : Fin 16 := ⟨(sgn a*n%16).toNat,by omega⟩
  have hl : (l.val:ℤ) = sgn a*n%16 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hpar : e = true ↔ l.val%2=0 := by
    have ht : (l.val:ℤ)%2 = (sgn a*n)%2 := by
      rw [hl,Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 16)]
    have hb : (sgn a*n)%2 = n%2 := by
      have heq : sgn a ≡ 1 [ZMOD 2] := by cases a <;> decide
      have hmul := heq.mul (Int.ModEq.refl n)
      rw [one_mul] at hmul
      exact hmul
    rw [hb] at ht
    rw [he,← ht]
    exact_mod_cast Iff.rfl
  obtain ⟨v,hv,h2⟩ := mod16 l e hpar
  let r : ℤ := 945*v.val + 784*sgn b + 288*sgn t
  have rr : r%2=1 ∧ r%3≠0 ∧ r%7≠0 := by
    unfold r
    cases b <;> cases t <;> norm_num [sgn] <;> omega
  refine ⟨sgn a,c e,r,hs,by cases e <;> decide,?_,rr.1,rr.2.1,rr.2.2,?_⟩
  · exact (show c e=1 ↔ e=true by cases e <;> decide).trans he
  intro k
  have hu : 1008*k+r ≡ sgn b [ZMOD 9] := by
    change (1008*k+r)%9 = sgn b%9
    unfold r
    omega
  have hw : 1008*k+r ≡ sgn t [ZMOD 7] := by
    change (1008*k+r)%7 = sgn t%7
    unfold r
    omega
  have hz : 1008*k+r ≡ (v.val:ℤ) [ZMOD 16] := by
    change (1008*k+r)%16 = (v.val:ℤ)%16
    unfold r
    omega
  have hi' : n ≡ (i.val:ℤ) [ZMOD 9] := by
    change n%9 = (i.val:ℤ)%9
    omega
  have hj' : sgn a*n ≡ (j.val:ℤ) [ZMOD 7] := by
    change sgn a*n%7 = (j.val:ℤ)%7
    omega
  have hl' : sgn a*n ≡ (l.val:ℤ) [ZMOD 16] := by
    change sgn a*n%16 = (l.val:ℤ)%16
    omega
  apply combine
  · have hg := Int.ModEq.of_dvd (show 2*c e^3 ∣ 16 by cases e <;> decide) (hl'.add (hz.pow 3))
    exact Eq.trans hg h2
  · unfold nine
    have h : (sgn a*n+(1008*k+r)^3)%9 = (sgn a*i.val+(sgn b)^3)%9 :=
      ((Int.ModEq.refl (sgn a)).mul hi').add (hu.pow 3)
    rw [h]
    exact h9
  · unfold seven
    have h : (sgn a*n+(1008*k+r)^3)%7 = ((j.val:ℤ)+(sgn t)^3)%7 :=
      hj'.add (hw.pow 3)
    rw [h]
    exact h7

theorem local_pair {n s a q D : ℤ} (hs : s=1 ∨ s= -1)
    (eq : s*n+q^3 = a^3*D) (hD : Good D) (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ_[p], x^3+y^3+((-s*q:ℤ):ℤ_[p])^3 = n := by
  obtain ⟨x,y,h⟩ := local_of_good hD p
  refine ⟨s*(a*x),s*(a*y),?_⟩
  push_cast
  apply transfer (s:=(s:ℤ_[p])) (by rcases hs with rfl|rfl <;> simp)
  have h' : (s:ℤ_[p])*n+q^3=(a:ℤ_[p])^3*D := by exact_mod_cast eq
  rw [h',← h]
  ring

end ThreeCubesResearch.PrimeCoordinateSelection
