import CubicHarmonicAvoidance
import SquarefreeCubicApplication

/-! At any unrepresented admissible target, the primes of actual, witnessed
first-power cancellation failures have divergent reciprocal sum. -/
noncomputable section
namespace ThreeCubesResearch.HarmonicCubeCancellation
open Finset PrimeDenominatorForms SumOfThreeCubes CubicHarmonicAvoidance
open scoped Classical

def FailsAt (n : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 3<p ∧ n.natAbs<p ∧ ∃ q : ℕ, 0<q ∧ Squarefree q ∧
    q.Coprime p ∧ q.Coprime n.natAbs ∧
    (∀ l : ℕ, l.Prime → l∣q → l<p) ∧
    IsSumOfThreeCubes (((p:ℤ)*q)^3*n) ∧ ¬IsSumOfThreeCubes ((q:ℤ)^3*n)

theorem hit_pair {n : ℤ} (unrep : ¬IsSumOfThreeCubes n) {D : ℕ}
    (positive : 0<D) (sq : Squarefree D)
    (large : ∀p : ℕ, p.Prime → p∣D → max 3 n.natAbs<p)
    (rep : IsSumOfThreeCubes ((D:ℤ)^3*n)) :
    ∃p q : ℕ, p*q∣D ∧ p.Prime ∧ 3<p ∧ n.natAbs<p ∧ 0<q ∧ Squarefree q ∧
      q.Coprime p ∧ q.Coprime n.natAbs ∧ (∀ l : ℕ, l.Prime → l∣q → l<p) ∧
      IsSumOfThreeCubes (((p:ℤ)*q)^3*n) ∧ ¬IsSumOfThreeCubes ((q:ℤ)^3*n) := by
  let G (k : ℕ) := k∣D ∧ IsSumOfThreeCubes ((k:ℤ)^3*n)
  have ex : ∃k, G k := ⟨D,dvd_refl _,rep⟩
  let d := Nat.find ex
  obtain ⟨dv,r⟩ : G d := Nat.find_spec ex
  have one : d≠1 := by rintro eq; exact unrep (by simpa [eq] using r)
  have d0 : d≠0 := fun z => positive.ne' (by simpa [z] using dv)
  have inhabited : d.primeFactors.Nonempty :=
    ⟨d.minFac,(Nat.minFac_prime one).mem_primeFactors (Nat.minFac_dvd d) d0⟩
  let p := d.primeFactors.max' inhabited
  have pm := d.primeFactors.max'_mem inhabited
  have pp : p.Prime := (Nat.mem_primeFactors.mp pm).1
  obtain ⟨q,eqn⟩ := (Nat.mem_primeFactors.mp pm).2.1
  change d=p*q at eqn
  have qp : 0<q := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at eqn
    exact d0 eqn
  have qd : q∣d := eqn ▸ dvd_mul_left q p
  have pd : p∣d := eqn ▸ dvd_mul_right p q
  have sqd := sq.squarefree_of_dvd dv
  have no : ¬p∣q := fun h => pp.not_isUnit (sqd p (eqn ▸ Nat.mul_dvd_mul_left p h))
  have top {l : ℕ} (lp : l.Prime) (lq : l∣q) : l<p :=
    lt_of_le_of_ne (Finset.le_max' _ _ (lp.mem_primeFactors (lq.trans qd) d0)) (fun e => no (e ▸ lq))
  have hn : n≠0 := by rintro rfl; exact unrep ⟨0,0,0,by norm_num⟩
  have ncp : q.Coprime n.natAbs := by
    apply Nat.coprime_of_dvd
    intro l lp lq ln
    have big := (le_max_right 3 n.natAbs).trans_lt (large l lp (lq.trans (qd.trans dv)))
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ln)) big
  have pbig := large p pp (pd.trans dv)
  refine ⟨p,q,eqn ▸ dv,pp,(le_max_left ..).trans_lt pbig,(le_max_right ..).trans_lt pbig,
    qp,sqd.squarefree_of_dvd qd,(pp.coprime_iff_not_dvd.mpr no).symm,ncp,
    fun _ lp lq => top lp lq,?_,?_⟩
  · simpa [eqn] using r
  · intro qr
    have less : q<d := eqn ▸ lt_mul_of_one_lt_left qp pp.one_lt
    exact Nat.find_min ex less ⟨qd.trans dv,qr⟩

theorem hit {n : ℤ} (unrep : ¬IsSumOfThreeCubes n) {D : ℕ}
    (positive : 0<D) (sq : Squarefree D)
    (large : ∀p : ℕ, p.Prime → p∣D → max 3 n.natAbs<p)
    (rep : IsSumOfThreeCubes ((D:ℤ)^3*n)) :
    ∃p : ℕ, p∣D ∧ FailsAt n p := by
  obtain ⟨p,q,dv,pp,l₃,ln,hq⟩ := hit_pair unrep positive sq large rep
  exact ⟨p,(dvd_mul_right p q).trans dv,pp,l₃,ln,q,hq⟩

theorem divergence (n : ℤ) (adm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) :
    ¬Summable (reciprocal (FailsAt n)) := by
  intro sum
  obtain ⟨a,b,c,d,ha,hc,irr,repr⟩ := of_admissible adm unrep
  obtain ⟨u,v,_,nz,sq,good⟩ := avoid (FailsAt n) sum a b c d ha hc irr (max 3 n.natAbs)
  let f := form a b c d u v
  have h := repr u v
  have rr : IsSumOfThreeCubes ((f.natAbs:ℤ)^3*n) := by
    rw [Int.natCast_natAbs]; rcases abs_choice f with e|e
    · rw [e]; exact h
    · rw [e]; obtain ⟨x,y,z,eq⟩ := h; refine ⟨-x,-y,-z,?_⟩
      linear_combination -eq
  obtain ⟨p,pd,fail⟩ := hit unrep (Int.natAbs_pos.mpr nz) sq
    (fun p pp dv => (good p pp (Int.natCast_dvd.mpr dv)).1) rr
  exact (good p fail.1 (Int.natCast_dvd.mpr pd)).2 fail

theorem integrality_iff_summable (n : ℤ) (adm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    IsSumOfThreeCubes n ↔ Summable (reciprocal (FailsAt n)) := by
  constructor
  · intro rep
    have empty (p : ℕ) : ¬FailsAt n p := by
      rintro ⟨_,_,_,q,_,_,_,_,_,_,nqr⟩
      obtain ⟨x,y,z,e⟩ := rep
      exact nqr ⟨q*x,q*y,q*z,by rw [e]; ring⟩
    have z : reciprocal (FailsAt n) = (fun _ : ℕ => (0:ℝ)) := by
      funext p; simp [reciprocal,empty p]
    rw [z]; exact summable_zero
  · intro summable
    by_contra h
    exact divergence n adm h summable

#print axioms divergence
#print axioms integrality_iff_summable
end ThreeCubesResearch.HarmonicCubeCancellation
