import PrimeChordPermutations

/-! The field-theoretic permutation count applied to the actual fourth
coordinate of the ordinary projective chord at two distinct prime places. -/
noncomputable section
namespace ThreeCubesResearch.PrimeChordTwoPlace
open CubicPath PrimeChordPermutations

def idx (i : Fin 6) (j : Fin 4) : Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![1,0,2,3],![1,2,0,3],![2,0,1,3],![2,1,0,3]] i j

def perm {R : Type*} (i : Fin 6) (P : Point R) : Point R := fun j => P (idx i j)

def inv (i : Fin 6) : Fin 6 := ![0,1,2,4,3,5] i

private theorem inv_inv : ∀ i, inv (inv i)=i := by decide

theorem perm_on {R : Type*} [CommRing R] (i : Fin 6) {m : R} {P : Point R}
    (h : On m P) : On m (perm i P) := by
  unfold On at *
  fin_cases i <;> simp [perm,idx] <;> linear_combination h

def failed {K : Type*} [Field K] (m : K) (P Q : Point K) : Finset (Fin 6) :=
  open Classical in Finset.univ.filter fun i => chord m P (perm i Q) 3=0

private theorem swap_chord {K : Type*} [Field K] (m : K) (P Q : Point K) (i : Fin 6) :
    chord m P (perm i Q) 3 = -chord m Q (perm (inv i) P) 3 := by
  fin_cases i <;> simp [chord,mix,perm,idx,inv] <;> ring

theorem left_bound {K : Type*} [Field K] (m : K) (P Q : Point K) (h3 : (3:K)≠0)
    (hp : On m P) (hq : On m Q) (p0 : P 3=0) (q0 : Q 3≠0)
    (nz : P 0≠0 ∨ P 1≠0 ∨ P 2≠0) (n2 : ¬cube (2:K)) (nm : ¬cube m)
    (n3 : ¬∃x:K,m=3*x^3) : (failed m P Q).card≤2 := by
  classical
  unfold On at hp hq
  have eqn : failed m P Q=bad (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2) := by
    ext i
    simp only [failed,bad,Finset.mem_filter,Finset.mem_univ,true_and]
    fin_cases i <;> simp [tests,perm,idx,chord,mix,corr,p0,q0]
  rw [eqn]
  apply at_most_two _ _ _ _ _ _ (m*Q 3^3) h3 (by simpa [p0] using hp) nz hq n2
  · rintro ⟨x,h⟩
    apply nm
    refine ⟨x/Q 3,?_⟩
    rw [div_pow]; exact (eq_div_iff (pow_ne_zero 3 q0)).mpr h
  · rintro ⟨x,h⟩
    apply n3
    refine ⟨x/Q 3,?_⟩
    rw [div_pow,←mul_div_assoc]
    exact (eq_div_iff (pow_ne_zero 3 q0)).mpr h

theorem right_bound {K : Type*} [Field K] (m : K) (P Q : Point K) (h3 : (3:K)≠0)
    (hp : On m P) (hq : On m Q) (p0 : P 3≠0) (q0 : Q 3=0)
    (nz : Q 0≠0 ∨ Q 1≠0 ∨ Q 2≠0) (n2 : ¬cube (2:K)) (nm : ¬cube m)
    (n3 : ¬∃x:K,m=3*x^3) : (failed m P Q).card≤2 := by
  have left := left_bound m Q P h3 hq hp q0 p0 nz n2 nm n3
  apply le_trans _ left
  apply Finset.card_le_card_of_injOn inv
  · intro i hi
    simpa [failed,swap_chord m P Q i] using hi
  · intro i _ j _ e
    simpa only [inv_inv] using congrArg inv e

def red (p : ℕ) (P : Point ℤ) : Point (ZMod p) := fun i => P i

private theorem red_chord (p : ℕ) (m : ℤ) (P Q : Point ℤ) (i : Fin 6) :
    ((chord m P (perm i Q) 3 : ℤ) : ZMod p)=chord (m:ZMod p) (red p P) (perm i (red p Q)) 3 := by
  fin_cases i <;> simp [chord,mix,red,perm,idx]

def good (p : ℕ) [Fact p.Prime] (m : ℤ) := ¬ cube (2:ZMod p) ∧ ¬cube (m:ZMod p) ∧
  ¬∃x:ZMod p,(m:ZMod p)=3*x^3

/-- At least two distinct ordinary permutation chords are simultaneously
nonzero in the denominator coordinate at both supplied primes. -/
theorem two_place (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (m : ℤ) (P Q : Point ℤ) (hp : On m P) (hq : On m Q)
    (pc : (3:ZMod p)≠0) (qc : (3:ZMod q)≠0) (gp : good p m) (gq : good q m)
    (pP : red p P 3=0) (pQ : red p Q 3≠0) (qP : red q P 3≠0) (qQ : red q Q 3=0)
    (nzP : red p P 0≠0 ∨ red p P 1≠0 ∨ red p P 2≠0)
    (nzQ : red q Q 0≠0 ∨ red q Q 1≠0 ∨ red q Q 2≠0) :
    ∃ I : Finset (Fin 6),2≤I.card ∧ ∀i∈I,let R := chord m P (perm i Q)
      On m R ∧ ¬(p:ℤ)∣R 3 ∧ ¬(q:ℤ)∣R 3 := by
  classical
  have onr (l : ℕ) {Z : Point ℤ} (h : On m Z) : On (m:ZMod l) (red l Z) := by
    unfold On at *
    dsimp [red]
    exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod l)) h
  let S := failed (m:ZMod p) (red p P) (red p Q)
  let T := failed (m:ZMod q) (red q P) (red q Q)
  have a := left_bound (m:ZMod p) (red p P) (red p Q) pc (onr _ hp) (onr _ hq) pP pQ nzP gp.1 gp.2.1 gp.2.2
  have b := right_bound (m:ZMod q) (red q P) (red q Q) qc (onr _ hp) (onr _ hq) qP qQ nzQ gq.1 gq.2.1 gq.2.2
  refine ⟨Finset.univ \ (S∪T),two_survive S T a b,?_⟩
  intro i hi
  have out := (Finset.mem_sdiff.mp hi).2
  refine ⟨chord_on hp (perm_on _ hq),?_,?_⟩
  · intro e
    apply out
    apply Finset.mem_union_left
    simpa [S,failed,←red_chord] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr e
  · intro e
    apply out
    apply Finset.mem_union_right
    simpa [T,failed,←red_chord] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr e

#print axioms left_bound
#print axioms right_bound
#print axioms two_place
end ThreeCubesResearch.PrimeChordTwoPlace
