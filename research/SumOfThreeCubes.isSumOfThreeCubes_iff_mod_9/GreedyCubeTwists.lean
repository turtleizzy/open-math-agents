import SquarefreeMinimalObstructions
import Mathlib.NumberTheory.Primorial

/-! A common unrepresented cube twist for every previously rejected prime.
Process primes in order, adjoining one if its cube preserves nonrepresentation. -/
noncomputable section
namespace ThreeCubesResearch.GreedyCubeTwists
open Finset SumOfThreeCubes
open scoped Classical

def Rep (n : ℤ) (d : ℕ) : Prop := IsSumOfThreeCubes ((d:ℤ)^3*n)

theorem scale {n : ℤ} {a b : ℕ} (dv : a∣b) (rep : Rep n a) : Rep n b := by
  obtain ⟨t,rfl⟩ := dv
  obtain ⟨x,y,z,e⟩ := rep
  exact ⟨t*x,t*y,t*z,by push_cast;linear_combination (t:ℤ)^3*e⟩

def stage (n : ℤ) (K : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t+1 =>
    let s := stage n K t
    if K<t ∧ t.Prime ∧ ¬Rep n (t*∏p∈s,p) then insert t s else s

def den (n : ℤ) (K t : ℕ) := ∏p∈stage n K t,p

def Rejected (n : ℤ) (K p : ℕ) : Prop := K<p ∧ p.Prime ∧ Rep n (p*den n K p)

theorem step (n : ℤ) (K t : ℕ) :
    stage n K (t+1) = if K<t ∧ t.Prime ∧ ¬Rep n (t*den n K t)
      then insert t (stage n K t) else stage n K t := rfl

theorem mem_stage {n : ℤ} {K p t : ℕ} :
    p∈stage n K t ↔ p<t ∧ K<p ∧ p.Prime ∧ ¬Rejected n K p := by
  induction t with
  | zero => simp [stage]
  | succ t ih =>
    rw [step]
    by_cases test : K<t ∧ t.Prime ∧ ¬Rep n (t*den n K t)
    · rw [if_pos test,mem_insert,ih]
      by_cases eq : p=t
      · subst p
        simp [Rejected,test.1,test.2.1,test.2.2]
      · simp only [eq,false_or]
        have lt : p<t+1 ↔ p<t := by omega
        rw [lt]
    · rw [if_neg test,ih]
      by_cases eq : p=t
      · subst p
        simp only [lt_irrefl,false_and,Nat.lt_succ_self,true_and,Rejected]
        tauto
      · have lt : p<t+1 ↔ p<t := by omega
        rw [lt]

theorem den_mono (n : ℤ) (K : ℕ) {s t : ℕ} (st : s≤t) : den n K s∣den n K t := by
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨ps,good⟩ := mem_stage.mp hp
  exact mem_stage.mpr ⟨ps.trans_le st,good⟩

theorem unrepresented {n : ℤ} (no : ¬IsSumOfThreeCubes n) (K t : ℕ) : ¬Rep n (den n K t) := by
  induction t with
  | zero => simpa [Rep,den,stage] using no
  | succ t ih =>
    have new : t∉stage n K t := fun h => (Nat.lt_irrefl t) (mem_stage.mp h).1
    change ¬Rep n (∏p∈stage n K (t+1),p)
    rw [step]
    split_ifs with h
    · simpa [prod_insert new,den] using h.2.2
    · exact ih

theorem den_primorial (n : ℤ) (K X : ℕ) : den n K (X+1) ∣ primorial X := by
  rw [primorial_eq_prod_primesLE]
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨lo,_,pr,_⟩ := mem_stage.mp hp
  exact Nat.mem_primesLE.mpr ⟨by omega,pr⟩

theorem prime_dvd_iff {n : ℤ} {K p t : ℕ} (pr : p.Prime) :
    p∣den n K t ↔ p∈stage n K t := by
  constructor
  · intro dv
    obtain ⟨l,hl,div⟩ := (pr.prime.dvd_finsetProd_iff id).mp dv
    have lp := (mem_stage.mp hl).2.2.1
    have eq := (Nat.dvd_prime lp).mp div
    rcases eq with one|eq
    · exact (pr.ne_one one).elim
    · exact eq ▸ hl
  · exact dvd_prod_of_mem id

theorem common {n : ℤ} (no : ¬IsSumOfThreeCubes n) (K X : ℕ) :
    let q := den n K (X+1)
    0<q ∧ Squarefree q ∧ q∣primorial X ∧ q≤4^X ∧ ¬Rep n q ∧
    (∀ l : ℕ,l.Prime → l∣q → K<l ∧ l≤X) ∧
    ∀ p : ℕ,p≤X → Rejected n K p → q.Coprime p ∧ Rep n (p*q) := by
  let q := den n K (X+1)
  have dv := den_primorial n K X
  have sq := (squarefree_primorial X).squarefree_of_dvd dv
  have pos := prod_pos (fun p (hp : p∈stage n K (X+1)) => (mem_stage.mp hp).2.2.1.pos)
  refine ⟨pos,sq,dv,(Nat.le_of_dvd (primorial_pos _) dv).trans (primorial_le_four_pow _),
    unrepresented no K _,?_,?_⟩
  · intro l lp ld
    obtain ⟨lo,g,_⟩ := mem_stage.mp ((prime_dvd_iff lp).mp ld)
    exact ⟨g,by omega⟩
  · intro p px rej
    refine ⟨(rej.2.1.coprime_iff_not_dvd.mpr (fun h => (mem_stage.mp ((prime_dvd_iff rej.2.1).mp h)).2.2.2 rej)).symm,?_⟩
    exact scale (Nat.mul_dvd_mul_left _ (den_mono n K (by omega : p≤X+1))) rej.2.2

/-- Each squarefree represented multiplier with primes beyond the cutoff has
a rejected prime. All of its prime factors would otherwise enter one stage. -/
theorem hits {n : ℤ} (no : ¬IsSumOfThreeCubes n) {K D : ℕ} (dp : 0<D)
    (sq : Squarefree D) (rough : ∀ p : ℕ,p.Prime → p∣D → K<p) (rep : Rep n D) :
    ∃p : ℕ,p∣D ∧ Rejected n K p := by
  by_contra! miss
  have sub : D.primeFactors⊆stage n K (D+1) := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_stage.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd dp dv),rough p pr dv,pr,miss p dv⟩
  have dv : D∣den n K (D+1) := by
    have prod := prod_dvd_prod_of_subset D.primeFactors (stage n K (D+1)) id sub
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree sq,den] using prod
  exact unrepresented no K _ (scale dv rep)

#print axioms common
#print axioms hits
end ThreeCubesResearch.GreedyCubeTwists
