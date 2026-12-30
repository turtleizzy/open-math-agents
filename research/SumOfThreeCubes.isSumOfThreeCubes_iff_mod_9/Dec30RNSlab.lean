import Dec30RNIncidence

/-! A union over common factors of the modulus and the three coefficients. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

variable {X Y : ℕ}

def slab (w : K.Plan) (L d X : ℕ) :=
  (region (-(X:ℤ)) (2*X+1)).biUnion fun v => eligible d v w L

theorem slab_bound (hd : 0 < d) (dl : d ∣ L) (w : K.Plan) (X : ℕ) :
    ((slab w L d X).card:ℝ)*d ≤ (A.B:ℝ)^4 * Fintype.card (K.Sample L) *
      ∑ v ∈ region (-(X:ℤ)) (2*X+1), charge K d v := by
  let S := region (-(X:ℤ)) (2*X+1)
  have h : ((slab w L d X).card:ℝ) ≤
      ∑ v ∈ S, ((eligible d v w L).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun v _ => card_bound hd dl w v

def events (w : K.Plan) (L q X : ℕ) : Finset (K.Sample L) :=
  (q.divisors.filter (· ≤ X)).biUnion fun g => slab w L (q/g) (X/g)

theorem member {g X : ℕ} {x : K.Sample L} (hq : 0 < q) (gq : g ∣ q) (small : g ≤ X)
    (z : v ∈ region (-(↑(X/g):ℤ)) (2*(X/g)+1))
    (t : prim (q/g) v) (e : (↑(q/g):ℤ) ∣ affine w v x) :
    x ∈ events w L q X := by
  refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨gq,hq.ne'⟩,small⟩,?_⟩
  exact mem_biUnion.mpr ⟨v,z,by rw [eligible,if_pos t,hit_mem];exact e⟩

#print axioms slab_bound
#print axioms member

end
end ThreeCubesResearch.RN
