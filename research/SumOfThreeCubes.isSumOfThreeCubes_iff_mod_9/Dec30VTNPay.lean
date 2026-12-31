import Dec30VTNWindow
import Dec30VTFull

/-! The cost of a non-lifting row on a quartic progression. -/
namespace ThreeCubesResearch.VT.Quart

open NX.Toric Finset WT

set_option maxHeartbeats 2200000

variable {f : ℕ → ℕ} {k t : ℕ} {j m x : ℤ}

theorem cost (z : Log.Track f) (h : 0≤j) (q : Log.Quiet f (Z j) k t)
    (r : ¬Trivial (A j) 1) : Solo.Payment k t 4 (level j).natAbs := by
  have c : CubeDetect.Noncube (Z j) := by
    intro y e
    exact r ((lift j h).mpr ⟨y.num,
      by simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num e.symm⟩)
  have i := Nat.le_of_dvd (Int.natAbs_pos.mpr c.ne)
    (Int.natAbs_dvd_natAbs.mpr (Solo.divides_self _))
  rw [Int.natAbs_natCast] at i
  have w := fourth j h
  have g : Z j ^ 4 ≤ level j := w.le
  have n := pos j h
  have b : ((Z j)^4).natAbs ≤ (level j).natAbs := by
    rw [←Int.ofNat_le,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos n,
      abs_of_nonneg (show 0≤Z j^4 by positivity)]
    exact g
  rw [Int.natAbs_pow] at b
  exact Solo.spend z c q ((Nat.pow_le_pow_left i 4).trans b)

def tests (f : ℕ → ℕ) (k t : ℕ) : ℤ := ∏ a∈range t, (f (k+a+1):ℤ)

theorem tests_pos (z : Log.Track f) (k t : ℕ) : 0<tests f k t := by
  apply prod_pos
  intro i _
  exact_mod_cast (z (k+i)).1.1.pos

theorem quiet (z : Log.Track f) (u : IsCoprime x (tests f k t))
    (v : Local (tests f k t) x) : Log.Quiet f x k t := by
  intro i g
  have d : (f (k+i+1):ℤ)∣tests f k t := dvd_prod_of_mem
    (fun a => (f (k+a+1):ℤ)) (mem_range.mpr g)
  obtain ⟨s,a⟩ := v.lower d 1
  rw [pow_one] at a
  refine ⟨fun w => ?_,s,?_⟩
  · exact (Nat.prime_iff_prime_int.mp (z (k+i)).1.1).not_isUnit
      (u.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp w) d)
  rw [←Int.cast_pow,ZMod.intCast_eq_intCast_iff]
  exact Int.modEq_of_dvd a

theorem many (z : Log.Track f) (k t : ℕ) {l h : ℤ} (r : 0≤l) (y : 0≤h) :
    let m := tests f k t
    ∃ j : ℤ, l<j ∧ Window m h j ∧ ∀ i : ℤ, 0 ≤ i → i≤h → let s := j+m*i
      Log.Quiet f (Z s) k t ∧ (i≠0 → Solo.Payment k t 4 (level s).natAbs) := by
  intro m
  have p : 0 < m := tests_pos z k t
  obtain ⟨j,a,b⟩ := window p y r
  refine ⟨j,a,b,?_⟩
  intro i e g s
  obtain ⟨_,u,v,_,_,_,w⟩ := b.all i e g
  have q := quiet z u v
  have sn : 0 ≤ s := add_nonneg b.nonneg (mul_nonneg p.le e)
  exact ⟨q,fun n => cost z sn q (mt w.mp n)⟩

#print axioms cost
#print axioms many

end ThreeCubesResearch.VT.Quart
