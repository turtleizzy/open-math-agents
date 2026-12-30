import Dec30VTBudget

/-! A power saving in the support bound for a single common initial block. -/
namespace ThreeCubesResearch.VT.Log

open Finset CubeDetect Monitor WT NX.Toric

set_option maxHeartbeats 2200000

variable {H t k : ℕ} {m n a b c d : ℤ} {f : ℕ → ℕ}

def Fits (H t : ℕ) :=
  ∀ S : Finset ℕ, (∀ p∈S, 0<p) → (∏ p∈S, p)≤H → 2*(∑ p∈S, size p)≤3*t

def Screen (H t : ℕ) (f : ℕ → ℕ) := Universal f ∧
  ∀ m : ℤ, Noncube m → volume m≤H → ∃ j : ℕ, j<t ∧ ¬WT.Good (f (j+1)) m

theorem screen (u : Fits H t) (B : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Screen H t f := by
  obtain ⟨P,v,w⟩ := assign (primes H)
  obtain ⟨f,l,y,q⟩ := detect v B t
  refine ⟨f,l,y,?_⟩
  intro m a z
  apply q _ a z
  exact (Nat.mul_le_mul_left _ (sum_le_sum fun p i => w _ (covered z i))).trans
    (u _ (fun _ i => (mem_Icc.mp (mem_filter.mp (covered z i)).1).1) z)

theorem recovers (s : Screen H t f) (q : Row n a b c d) (p : Primitive a b c) (v : d≠0)
    (l : overlap a b c≤H ∨ d.natAbs≤H) (r : Matches f 0 t a b) : Menu.Cubes a b c := by
  apply q.ratio v p
  by_contra w
  have z := shared q v
  have e : volume (a*b^2)≤H := by
    rcases l with i|i
    · obtain ⟨x,y,_⟩ := q.nz v
      exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
        (Int.natAbs_pos.mpr (mul_ne_zero x y))) z.2).trans i
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr v) z.1).trans i
  obtain ⟨j,h,k⟩ := s.2 _ (untrivial w (q.nz v).2.1) e
  apply k
  simpa only [zero_add] using r.good s.1 j h

theorem choose (w : 0<k) (H : ℕ) :
    ∃ t : ℕ, Fits H t ∧ 3*k*t ≤ 2*(k+1)*Nat.log 3 H + 2*loss k+3*k := by
  let a := 2*((k+1)*Nat.log 3 H+loss k)
  let b := 3*k
  let t := a/b+1
  have bp : 0<b := by unfold b;positivity
  have r : a < b*t := by
    unfold t
    rw [mul_add,mul_one]
    have y := Nat.mod_add_div a b
    have z := Nat.mod_lt a bp
    omega
  refine ⟨t,?_,?_⟩
  · intro S q e
    apply le_of_mul_le_mul_left _ w
    calc
      _ = 2*(k*(∑ p∈S, size p)) := by ring
      _ ≤ a := Nat.mul_le_mul_left _ (budget k e q)
      _ ≤ _ := by unfold b at r;rw [show k*(3*t)=3*k*t by ring];exact r.le
  change b*(a/b+1) ≤ _
  rw [mul_add,mul_one]
  have y := Nat.mul_div_le a b
  apply (Nat.add_le_add_right y b).trans_eq
  unfold a b
  ring

theorem power (w : 0<k) (e : 0<H) (B : ℕ) :
    ∃ (t : ℕ) (f : ℕ → ℕ), f 0=B ∧ Screen H t f ∧
      (3^t)^(3*k) ≤ 3^(2*loss k+3*k)*H^(2*(k+1)) := by
  obtain ⟨t,u,r⟩ := choose w H
  obtain ⟨f,y,z⟩ := screen u B
  refine ⟨t,f,y,z,?_⟩
  calc
    _ = 3^(3*k*t) := by rw [←pow_mul,mul_comm t]
    _ ≤ 3^(2*(k+1)*Nat.log 3 H + 2*loss k+3*k) := Nat.pow_le_pow_right (by decide) r
    _ = 3^(2*loss k+3*k)*(3^Nat.log 3 H)^(2*(k+1)) := by
      rw [←pow_mul,←pow_add];congr 1;ring
    _ ≤ _ := by gcongr; exact Nat.pow_log_le_self _ e.ne'

#print axioms screen
#print axioms recovers
#print axioms choose
#print axioms power

end ThreeCubesResearch.VT.Log
