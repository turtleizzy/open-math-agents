import HarmonicCubeCancellation

/-! Conditional solely on the explicitly stated supply of subgroup-supported
rough denominators from the analytic sieve, localization of genuine
first-power failures, including every prime of the cofactor. -/
namespace ThreeCubesResearch.SplitSubgroupCancellation
open SumOfThreeCubes HarmonicCubeCancellation

def Supported (S : ℕ → Prop) (D : ℕ) : Prop := ∀p, p.Prime → p∣D → S p

def Supply (n : ℤ) (S : ℕ → Prop) (c : ℕ) : Prop := ∀L : ℕ,
  ∃Y D : ℕ, L<Y ∧ 0<D ∧ Squarefree D ∧ D<Y^c ∧
    (∀p : ℕ, p.Prime → p∣D → Y<p) ∧ Supported S D ∧
    IsSumOfThreeCubes ((D:ℤ)^3*n)

theorem localized {n : ℤ} {S : ℕ → Prop} {c : ℕ} (supply : Supply n S c)
    (unrep : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃p q : ℕ, L<p ∧ p.Prime ∧ S p ∧ 0<q ∧ Squarefree q ∧ q<p^c ∧
      q.Coprime p ∧ q.Coprime n.natAbs ∧ Supported S q ∧
      (∀l : ℕ,l.Prime → l∣q → l<p) ∧
      IsSumOfThreeCubes (((p:ℤ)*q)^3*n) ∧ ¬IsSumOfThreeCubes ((q:ℤ)^3*n) := by
  obtain ⟨Y,D,Ybig,positive,sq,height,rough,supp,repr⟩ := supply (max L (max 3 n.natAbs))
  have lg (p : ℕ) (hp : p.Prime) (hd : p∣D) : max 3 n.natAbs<p := by
    have := rough p hp hd
    omega
  obtain ⟨p,q,dv,hp,_,_,qp,qs,qcp,qcn,less,up,down⟩ := hit_pair unrep positive sq lg repr
  have pd : p∣D := (dvd_mul_right p q).trans dv
  have qd : q∣D := (dvd_mul_left q p).trans dv
  have yp := rough p hp pd
  have qsmall : q<p^c := (Nat.le_of_dvd positive qd).trans_lt
    (height.trans_le (Nat.pow_le_pow_left yp.le _))
  exact ⟨p,q,by omega,hp,supp p hp pd,qp,qs,qsmall,qcp,qcn,
    fun l hl hd => supp l hl (hd.trans qd),less,up,down⟩

theorem integral_of_cancellation {n : ℤ} {S : ℕ → Prop} {c : ℕ}
    (supply : Supply n S c) (L : ℕ)
    (cancel : ∀p q : ℕ, L<p → p.Prime → S p → 0<q → Squarefree q → q<p^c →
      q.Coprime p → q.Coprime n.natAbs → Supported S q →
      (∀l : ℕ,l.Prime → l∣q → l<p) →
      IsSumOfThreeCubes (((p:ℤ)*q)^3*n) → IsSumOfThreeCubes ((q:ℤ)^3*n)) :
    IsSumOfThreeCubes n := by
  by_contra h
  obtain ⟨p,q,lp,hp,sp,qp,qs,small,cp,cn,su,le,up,down⟩ := localized supply h L
  exact down (cancel p q lp hp sp qp qs small cp cn su le up)

#print axioms localized
#print axioms integral_of_cancellation
end ThreeCubesResearch.SplitSubgroupCancellation
