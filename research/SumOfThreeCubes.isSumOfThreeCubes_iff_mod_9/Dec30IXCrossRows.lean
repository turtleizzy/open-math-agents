import Dec30IXCrossBounds
import Dec30IXCrossGrid

/-! A cube-root displacement at an unbounded sequence of odd levels congruent to three modulo nine. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 900000

/-- All signed coordinates appear explicitly. The pair sum and the
difference use the second and third positions, with the first two
positions adding to negative one. -/
def Rows (n v : ℤ) : Prop :=
  ∀ L : ℤ, ∃ a b d c H J : ℤ,
    a+b = -1 ∧ b+d=c ∧ b-d=H ∧
    a^3+b^3+d^3 = n+3*c*J ∧
    3*c*(H^2-4*J) = 4*(n-a^3)-c^3 ∧
    (H^2-4*J)%4=c^2%4 ∧
    L < c ∧ L < H ∧ L < J ∧ J%6=3 ∧
    0 < J ∧ 4*J < H ∧ J^3 ≤ 22000000*v^2*H ∧
    (H-1)^2 < H^2-4*J ∧ H^2-4*J < H^2

theorem residue (v m k : ℤ) (hv : v%18=1) (e : W v m k = 0) :
    j v k % 6 = 3 := by
  obtain ⟨r,hr⟩ : ∃ r : ℤ, v=18*r+1 := ⟨v/18, by omega⟩
  unfold W delta at e
  unfold j
  rw [hr] at e ⊢
  ring_nf at e ⊢
  omega

theorem many_rows (v : ℤ) (h : Seed v) (hv' : v%18=1) :
    Rows (3*v*(v-72)^3) v := by
  intro L
  have hv := h.1
  obtain ⟨m,k,e,hm,_,hk⟩ := grow h (|L|+2*v^2+620*v+600) (by positivity)
  have hv2 := sq_nonneg v
  have hl := le_abs_self L
  have hl' := abs_nonneg L
  have hp : 0 < m := by omega
  have hq : 0 < k := by omega
  have hm' : 5*v ≤ m := by omega
  have hj : L < j v k ∧ 0 < j v k := by
    unfold j
    constructor <;> omega
  have hm3 : m ≤ m^3 := by
    have h2 : m ≤ m^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]
  obtain ⟨hH,hc,gap⟩ := coordinate_bounds hv hm' hq e
  refine ⟨-x v m k, x v m k-1, -z v m k, x v m k-z v m k-1, z v m k+x v m k-1,
    j v k, by ring, by ring, by ring, ?_, ?_, ?_, by omega, by omega, hj.1,
    residue v m k hv' e, hj.2, gap, error_bound hv hm' hq e hj.2, ?_, ?_⟩
  · have q := cubes v m k e
    unfold level at q
    linear_combination -q
  · have q := row v m k e
    unfold level at q
    linear_combination -q
  · ring_nf
    omega
  · nlinarith only [gap,hj.2]
  · omega

theorem hard_levels (M : ℤ) :
    ∃ v : ℤ, M < v ∧ 775 ≤ v ∧ v%18=1 ∧
      M < 3*v*(v-72)^3 ∧ 3*v*(v-72)^3%18=3 ∧ Rows (3*v*(v-72)^3) v := by
  obtain ⟨v,hv,hv',r,h⟩ := levels M
  refine ⟨v,hv,hv',r,hv.trans_le ?_,?_,many_rows v h r⟩
  · have hu : 0 < (v-72)^3 := by
      have : 0 < v-72 := by omega
      positivity
    nlinarith only [hv',hu,mul_nonneg (show 0 ≤ v by omega)
      (show 0 ≤ (v-72)^3-1 by omega)]
  · obtain ⟨q,e⟩ : ∃ q : ℤ, v=18*q+1 := ⟨v/18, by omega⟩
    rw [e]
    ring_nf
    omega

#print axioms residue
#print axioms many_rows
#print axioms hard_levels

end ThreeCubesResearch.IX.Cross
