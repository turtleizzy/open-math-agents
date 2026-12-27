import Dec27CyScalar

/-! The scalar is dense in the real numbers even with a prescribed congruence to one. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Unscaled Filter Topology

def real_ratio (p : ℝ × ℝ × ℝ) :=
  1-3*(3*p.1+3*p.2.1+p.2.2-6)/p.2.1

theorem realize_real (u : ℝ) :
    ∃ (x z : ℝ), x*(-1)*z=1 ∧ real_ratio (x,-1,z)=u := by
  let t := (u+26)/3
  let q := Real.sqrt (t^2+12)
  have hq : q^2=t^2+12 := Real.sq_sqrt (by positivity)
  refine ⟨(t+q)/6,(t-q)/2,by linear_combination hq/12,?_⟩
  simp only [real_ratio]
  unfold t
  ring

variable {n m S : ℤ} {A B C : Vec ℤ}

theorem locate (h : Result n (3*m) S A B C) (hs : S≠0) :
    real_ratio ((↑(N n A):ℝ)/S,(↑(N n B):ℝ)/S,(↑(N n C):ℝ)/S)=
      ↑(ratio n S A B C) := by
  have hy : (↑(N n B):ℝ)≠0 := by exact_mod_cast force_ne (dvd_mul_right _ _) h.unitB
  have ht : (S:ℝ)≠0 := by exact_mod_cast hs
  simp only [real_ratio,ratio,error]
  push_cast
  field_simp

theorem dense (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    (K : ℤ) {u v : ℝ} (hu : u<v) :
    ∃ S A B C, K < |S| ∧ Result n (3*m) S A B C ∧
      (↑(ratio n S A B C):ℝ) ∈ Set.Ioo u v := by
  obtain ⟨x,z,hx,hg⟩ := realize_real ((u+v)/2)
  have ct : ContinuousAt real_ratio (x,-1,z) := by
    unfold real_ratio
    fun_prop (disch := norm_num)
  have hmid : real_ratio (x,-1,z) ∈ Set.Ioo u v := by
    rw [hg]
    exact ⟨by linarith,by linarith⟩
  have hv := ct.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmid)
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp hv
  obtain ⟨S,A,D,C,k,r,g⟩ := approximate hn h4 h5 hm hx op mem (max K 0)
  have ns := abs_pos.mp (lt_of_le_of_lt (le_max_right ..) k)
  refine ⟨S,A,D,C,lt_of_le_of_lt (le_max_left ..) k,r,?_⟩
  rw [← locate r ns]
  exact sub g

#print axioms dense

end
end ThreeCubesResearch.CycleMatrix
