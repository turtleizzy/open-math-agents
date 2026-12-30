import Dec30SievePole

/-! Combining the prime series for a finite union of reduced residue classes. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 1200000

variable {C D : ℝ}

variable {q : ℕ} {s : ℝ}

def pieces (A : Finset (ZMod q)) (n : ℕ) := ∑ a ∈ A, part a n

def density (A : Finset (ZMod q)) : ℝ := A.card / (q.totient:ℝ)

def allowed (A : Finset (ZMod q)) (n : ℕ) : Prop :=
  n.Prime ∧ (n:ZMod q) ∈ A

instance (A : Finset (ZMod q)) (n : ℕ) : Decidable (allowed A n) := by
  unfold allowed
  infer_instance

theorem pieces_eq (A : Finset (ZMod q)) (n : ℕ) :
    pieces A n=if allowed A n then Real.log n else 0 := by
  by_cases h : n.Prime
  · simp only [pieces,part,allowed,h,if_true,true_and,residueClass,Set.indicator,
      Set.mem_ofPred_eq,vonMangoldt_apply_prime h]
    rw [sum_ite_eq]
  simp [pieces,part,allowed,h]

theorem pieces_series (A : Finset (ZMod q)) (h : 1< s) :
    Summable fun n => pieces A n / (n:ℝ)^s := by
  induction A using Finset.induction_on with
  | empty => simp [pieces]
  | @insert a A i ih =>
    simpa only [pieces,sum_insert i,add_div] using (prime_series a h).add ih

theorem pieces_pole [NeZero q] {A : Finset (ZMod q)} (h : ∀ a ∈ A, IsUnit a) :
    ∃ B : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      density A/(s-1)-B ≤ ∑' n, pieces A n/(n:ℝ)^s := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [pieces,density]⟩
  | @insert a A i ih =>
    obtain ⟨b,t⟩ := ih (fun x u => h x (mem_insert_of_mem u))
    obtain ⟨c,v⟩ := class_pole (h a (mem_insert_self _ _))
    refine ⟨c+b,?_⟩
    intro s m
    have j : density (insert a A)=(q.totient:ℝ)⁻¹ + density A := by
      rw [density,density,card_insert_of_notMem i,Nat.cast_add,Nat.cast_one]
      ring
    rw [j,add_div,add_sub_add_comm]
    refine (add_le_add (v s m) (t s m)).trans ?_
    rw [←(prime_series a m.1).tsum_add (pieces_series A m.1)]
    simp only [pieces,sum_insert i,add_div,le_refl]

#print axioms pieces_eq
#print axioms pieces_pole

end

end ThreeCubesResearch.Sieve
