import Dec30LCHit

/-! A triple determines all the coordinates at which its prime exponent can be increased. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

theorem Hit.glue (row : Row n T) (bp : 0 < b) (pr : primes I)
    (e : Hit n T b X) (x : ∀ p ∈ I, Hit n T (b*p) X) :
    Hit n T (modAt b I) X := by
  refine ⟨fun i => ?_,merge_moduli bp pr e.target fun p v => (x p v).target⟩
  have d (q) (a : q ∣ modAt b I) (z : Hit n T q X) :
      (q:ℤ)^1 ∣ X i - T (modAt b I) i := by
    have y := modAt.pos bp pr
    have v := row.compatible q _ (Nat.pos_of_dvd_of_pos a y) y a i
    simpa using dvd_sub (z.residue i) v
  have t := merge_moduli bp pr (d b (dvd_mul_right ..) e)
    fun p v => d _ (modAt.single b v) (x p v)
  simpa only [pow_one] using t

def support (n : ℤ) (T : ℕ → Vec) (b : ℕ) (S : Finset ℕ) (X : Vec) :=
  S.filter fun p => Hit n T (b*p) X

theorem primes.subset (u : primes S) (s : I ⊆ S) : primes I :=
  fun p v => u p (s v)

theorem Hit.mask (row : Row n T) (bp : 0 < b) (pr : primes S)
    (s : I ⊆ S) (e : Hit n T (modAt b I) X) :
    I ⊆ support n T b S X := by
  intro p v
  exact mem_filter.mpr ⟨s v,Hit.down row e (modAt.pos bp (pr.subset s)) (modAt.single b v)⟩

theorem from_mask (row : Row n T) (bp : 0 < b) (pr : primes S)
    (e : Hit n T b X) (m : I ⊆ support n T b S X) : Hit n T (modAt b I) X :=
  Hit.glue row bp (pr.subset (m.trans (filter_subset ..))) e
    fun _ v => (mem_filter.mp (m v)).2

#print axioms Hit.glue
#print axioms from_mask

end
end ThreeCubesResearch.LC
