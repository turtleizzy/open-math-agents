import Dec30APCorrection

/-! The logarithmic coefficient after imposing one further cubic residue condition. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

theorem step (d : 3 ∣ L) (a : m≠0) (b : u'≠0)
    (h : Rate (Event L T m) w) (i : Rate (Event L T (m*u')) w)
    (j : Rate (Event L T (m*u'^2)) w) (k : Rate (Event L T u') u) :
    Rate (Event L (u'::T) m) ((w+w+w-2*u)/3) := by
  let A := Event L T m
  let B := Event L T (m*u')
  let C := Event L T (m*u'^2)
  let D := Event L T u'
  let f (p : ℕ) := flag A p+flag B p+flag C p-2*flag D p
  obtain ⟨r,h⟩ := h
  obtain ⟨s,i⟩ := i
  obtain ⟨t,j⟩ := j
  obtain ⟨l,k⟩ := k
  apply correction (F:=f) (c:=r+s+t-2*l) _ (by norm_num)
  · filter_upwards [eventually_gt_atTop m.natAbs,eventually_gt_atTop u'.natAbs] with p m1 u1
    exact identity d (PellGrid.away a m1) (PellGrid.away b u1)
  apply (((h.add i).add j).sub (k.const_mul 2)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have v : 1< z := hz
  have e : value f z=value (flag A) z+value (flag B) z+value (flag C) z-2*value (flag D) z := by
    apply HasSum.tsum_eq
    apply ((((flag_sum A v).hasSum.add (flag_sum B v).hasSum).add (flag_sum C v).hasSum).sub
      ((flag_sum D v).hasSum.mul_left 2)).congr_fun
    intro p
    unfold f
    ring
  rw [e]
  unfold A B C D
  ring

#print axioms step
end

end ThreeCubesResearch.AP
