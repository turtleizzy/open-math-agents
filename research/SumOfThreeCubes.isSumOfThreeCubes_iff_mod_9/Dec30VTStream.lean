import Dec30VTLate

/-! One sequence for all signed levels and all intervals. The growth condition depends only
on the primes shared by at least two entries of the row. -/
namespace ThreeCubesResearch.VT.Log

open CubeDetect WT Monitor NX.Toric SumOfThreeCubes
open scoped Classical

set_option maxHeartbeats 2200000

variable {f : ℕ → ℕ} {n a b c d : ℤ} {k t u : ℕ}

def common (a b c d : ℤ) := Nat.gcd (overlap a b c) d.natAbs

def weight (a b c d : ℤ) := ∏ p∈(common a b c d).primeFactors, p

theorem common_pos (e : d≠0) (a b c : ℤ) : 0<common a b c d :=
  Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr e)

theorem upper (q : Row n a b c d) (e : d≠0) :
    weight a b c d ≤ min (overlap a b c) d.natAbs := by
  obtain ⟨i,j,_⟩ := q.nz e
  have l : weight a b c d ∣ common a b c d := Nat.prod_primeFactors_dvd _
  exact le_min (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (mul_ne_zero i j))) (l.trans (Nat.gcd_dvd_left _ _)))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr e) (l.trans (Nat.gcd_dvd_right _ _)))

theorem weight_bound (q : Row n a b c d) (e : d≠0) :
    volume (a*b^2) ≤ weight a b c d := by
  have y := shared q e
  have l : volume (a*b^2) ∣ common a b c d := Nat.dvd_gcd y.2 y.1
  have v : 0<weight a b c d := Finset.prod_pos fun _ i => (Nat.prime_of_mem_primeFactors i).pos
  refine Nat.le_of_dvd v (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_)
  intro p i
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp i).1,
    (Finset.dvd_prod_of_mem (fun p => p) i).trans l,(common_pos e a b c).ne'⟩

theorem small (r : Track f) (q : Row n a b c d) (e : d≠0) (h : Matches f k t a b)
    (l : rate u k (weight a b c d)<(3^t)^(3*u)) : Trivial a b := by
  by_contra z
  have y : Quiet f (a*b^2) k t := h.good (universal r)
  exact l.not_ge ((bound r (untrivial z (q.nz e).2.1) y u).trans (monotone_rate (weight_bound q e)))

def Reach (f : ℕ → ℕ) (n : ℤ) :=
  ∃ a b c d : ℤ, Row n a b c d ∧ Primitive a b c ∧ d≠0 ∧
    ∃ u k t : ℕ, Matches f k t a b ∧ rate u k (weight a b c d)<(3^t)^(3*u)

theorem reach_iff (r : Track f) : Reach f n ↔ NX.Toric.Good n := by
  constructor
  · rintro ⟨a,b,c,d,q,p,e,u,k,t,h,l⟩
    exact ⟨a,b,c,d,q,p,e,small r q e h l⟩
  intro y
  obtain ⟨a,b,c,d,q,p,e,k,w⟩ := (fixed_iff (universal r) n).mpr y
  obtain ⟨t,v⟩ := pow_unbounded_of_one_lt (rate 1 k (weight a b c d)) (by decide : 1<(3:ℕ))
  exact ⟨a,b,c,d,q,p,e,1,k,t,fun i _ => w _ ⟨k+i,by omega,rfl⟩,
    v.trans_le (Nat.le_self_pow (by decide) _)⟩

def Goal (f : ℕ → ℕ) (n : ℤ) :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ ∃ g m : ℤ, 0<g ∧ n=g^3*m ∧ Reach f m

theorem signed (r : Track f) (n : ℤ) : Goal f n ↔ IsSumOfThreeCubes n := by
  have e : Goal f n ↔ Menu.Goal n := by simp only [Goal,Menu.Goal,Menu.early_iff,reach_iff r]
  exact e.trans (Menu.signed n)

theorem remaining (r : Track f) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ n : ℤ, Index.Allowed n → Goal f n := by
  simpa only [signed r,Menu.signed] using Menu.remaining

#print axioms upper
#print axioms small
#print axioms reach_iff
#print axioms signed
#print axioms remaining

end ThreeCubesResearch.VT.Log
