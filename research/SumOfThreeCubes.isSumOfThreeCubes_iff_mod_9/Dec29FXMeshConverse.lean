import Dec29FXMeshWinner

/-! A sufficiently small constant in the exponent-4/3 compatible family bound
forces an integral point, for all positive moduli. This does not prove that
the family exists at that constant. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS Finset

variable {S : Finset ℕ} {n : ℤ} {M : ℕ} {T : ℕ → Vec}

theorem recover (ps : PrimeSet S n M) (big : 40000 ≤ S.card)
    (fam : Family n (factor n M) T) : Represented n := by
  by_contra hn
  obtain ⟨J,size⟩ := fam.size
  let K := 100 + M^8 + J + n.natAbs
  have start : 2 ≤ K := by unfold K; omega
  apply hn
  apply extraction_recovery fam ps big start
  intro t ht U sub len
  unfold K at ht
  exact chart_winner fam (ps.subset sub) size len hn (by omega) (by omega)
    (by omega) (by rw [←Int.natCast_natAbs]; exact_mod_cast (show n.natAbs ≤ t by omega))

theorem constant (h : Represented n) : ∃ T, ∀ C : ℤ, Family n C T := by
  obtain ⟨x,y,z,val⟩ := h
  let X : Vec := ![x,y,z]
  refine ⟨fun _ => X,fun C => ⟨fun q _ => ?_,fun q r _ _ _ i => ?_,?_⟩⟩
  · simp [X,cube,val]
  · simp
  · let g := fun i => ((C*|X i|)^3).natAbs
    refine ⟨∑ i, g i,?_⟩
    intro q hq i
    have gi := (single_le_sum (f := g) (fun i _ => Nat.zero_le _) (mem_univ i)).trans hq
    have abs : |(C*|X i|)^3| ≤ (q:ℤ)^4 := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast gi.trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) q)
    exact (le_abs_self _).trans abs

theorem criterion (ps : PrimeSet S n M) (big : 40000 ≤ S.card) :
    Represented n ↔ ∃ T, Family n (factor n M) T := by
  constructor
  · intro h
    obtain ⟨U,f⟩ := constant h
    exact ⟨U,f _⟩
  · rintro ⟨U,f⟩
    exact recover ps big f

theorem many_primes (n0 : n ≠ 0) (d : ℕ) :
    ∃ S M, PrimeSet S n M ∧ S.card = d ∧ 0 < M := by
  induction d with
  | zero => exact ⟨∅,1,by simp [PrimeSet]⟩
  | succ d ih =>
    obtain ⟨U,N,ps,len,_⟩ := ih
    obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (N+(3*n).natAbs+1)
    have fresh : p ∉ U := by
      intro mem
      have := (ps _ mem).2.1
      omega
    refine ⟨insert p U,p,?_,by rw [card_insert_of_notMem fresh,len],hp.pos⟩
    intro q hq
    rcases mem_insert.mp hq with eq | mem
    · subst q
      refine ⟨hp,le_rfl,?_⟩
      intro dvd
      rw [Int.natCast_dvd] at dvd
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (by decide) n0)) dvd
      omega
    · obtain ⟨pr,b,m⟩ := ps q mem
      exact ⟨pr,by omega,m⟩

/-- Independent choices of the compatible family for each positive integer
factor suffice. At each factor the bound need only hold eventually. -/
theorem all_constants (n : ℤ) :
    Represented n ↔ ∀ C : ℤ, 0 < C → ∃ T, Family n C T := by
  constructor
  · intro h C _
    obtain ⟨U,f⟩ := constant h
    exact ⟨U,f _⟩
  · intro h
    by_contra hn
    obtain ⟨S,M,ps,len,mp⟩ := many_primes (nz_of_absent hn) 40000
    exact hn ((criterion ps len.ge).mpr (h _ (factor_lower (nz_of_absent hn) mp)))

#print axioms recover
#print axioms constant
#print axioms criterion
#print axioms many_primes
#print axioms all_constants

end ThreeCubesResearch.MeshSharp
