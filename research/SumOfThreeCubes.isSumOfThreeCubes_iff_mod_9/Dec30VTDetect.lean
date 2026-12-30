import Dec30VTFourth

/-! Detect the two factors separately with the same block of primes. -/
namespace ThreeCubesResearch.VT

open WT

set_option maxHeartbeats 1800000

variable {m n U V : ℤ} {p : Chart n} {f : ℕ → ℕ} {k t R H : ℕ}

theorem forced (r : Rapid f) (g : Through f k t m)
    (x : Pair m R) (w : R≤H) (s : 9*2^k*height H < 3^t) : Cube m := by
  by_contra a
  have v : CubeDetect.Noncube m := by
    intro y l
    exact a ⟨y.num,by simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num l.symm⟩
  exact (not_lt_of_ge ((r.bound v g x).trans (Nat.mul_le_mul_left _ (mono_height w)))) s

def Match (f : ℕ → ℕ) (k t : ℕ) (p : Chart n) (U V : ℤ) :=
  Through f k t (p.P U V) ∧ Through f k t (p.b^2*V)

theorem forced_third (r : Rapid f) (h : p.Ready U V) (u : Match f k t p U V)
    (s : 9*2^k*height (p.price U V) < 3^t) : Cube (p.C U V) := by
  apply h.third.mpr
  refine ⟨forced r u.1 ?_ (le_max_left _ _) s,forced r u.2 ?_ (le_max_right _ _) s⟩
  · exact ⟨(p.P U V).natAbs,1,by simp⟩
  exact ⟨V.natAbs,p.b.natAbs,by rw [Int.natAbs_mul,Int.natAbs_pow,mul_comm],mul_comm _ _⟩

theorem detect (r : Rapid f) (h : p.Ready U V) (q : p.Q U V=1)
    (u : Match f k t p U V) (s : 9*2^k*height (p.price U V) < 3^t) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := h.solve q (forced_third r h u s)

theorem detect_fourth (r : Rapid f) (a : p.a≠0) (h : p.Ready U V) (q : p.Q U V=1)
    (u : Match f k t p U V) (v : p.factor*p.size U V ≤ H^4)
    (s : 9*2^k*height H < 3^t) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  apply detect r h q u
  have y := (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp ((p.price_fourth a U V).trans v)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (mono_height y)) s

#print axioms detect
#print axioms detect_fourth

end ThreeCubesResearch.VT
