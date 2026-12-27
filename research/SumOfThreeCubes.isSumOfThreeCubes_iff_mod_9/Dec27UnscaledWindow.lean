import Dec27UnscaledRealize
import Mathlib.Analysis.Real.Sqrt

/-! Density on the whole real product locus and both signs of the trace error. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid ThreeFactors Filter Topology

variable {n m S : ℤ} {A D C : Vec ℤ}

noncomputable def third (n : ℤ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1,p.2.1,(1-n*p.2.2^3)/(p.1*p.2.1))

theorem Result.coord (h : Result n (3*m) S A D C) (hs : S≠0) :
    third n ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(1:ℝ)/S)=
      ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(↑(N n C):ℝ)/S) := by
  have hx : (↑(N n A):ℝ)≠0 := by exact_mod_cast force_ne (dvd_mul_right _ _) h.unitA
  have hy : (↑(N n D):ℝ)≠0 := by exact_mod_cast force_ne (dvd_mul_right _ _) h.unitB
  have ht : (S:ℝ)≠0 := by exact_mod_cast hs
  have he := congrArg (Int.cast (R:=ℝ)) (prod_eq h.product)
  push_cast at he
  simp only [third,Prod.mk.injEq,true_and]
  field_simp
  linear_combination -he

theorem approximate (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    {X Y Z : ℝ} (h : X*Y*Z=1)
    {U : Set (ℝ × ℝ × ℝ)} (hu : IsOpen U) (hz : (X,Y,Z) ∈ U) (K : ℤ) :
    ∃ S A D C, K < |S| ∧ Result n (3*m) S A D C ∧
      ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(↑(N n C):ℝ)/S) ∈ U := by
  have xy : X*Y≠0 := fun z => by rw [z,zero_mul] at h; exact zero_ne_one h
  have ct : ContinuousAt (third n) (X,Y,0) := by
    unfold third
    fun_prop (disch := exact xy)
  have eq : third n (X,Y,0)=(X,Y,Z) := by
    simp only [third,zero_pow (by decide : 3≠0),mul_zero,sub_zero]
    rw [(div_eq_iff xy).mpr (show 1=Z*(X*Y) by rw [_root_.mul_comm Z,h])]
  have hv := ct.preimage_mem_nhds (hu.mem_nhds (show third n (X,Y,0) ∈ U by rwa [eq]))
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp hv
  obtain ⟨S,A,D,C,k,r,g⟩ := realize hn h4 h5 hm op mem (max K 0)
  have ns := abs_pos.mp (lt_of_le_of_lt (le_max_right ..) k)
  refine ⟨S,A,D,C,lt_of_le_of_lt (le_max_left ..) k,r,?_⟩
  rw [←r.coord ns]
  exact sub g

theorem window (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    (K : ℤ) {u v : ℝ} (hu : u<v) :
    ∃ S A D C, K < |S| ∧ Result n (3*m) S A D C ∧
      (↑(error n S A D C):ℝ)/S ∈ Set.Ioo u v := by
  let T := (u+v)/6+3
  let Q := Real.sqrt (T^2+4/3)
  have hq : Q^2=T^2+4/3 := Real.sq_sqrt (by positivity)
  have eq : (-1:ℝ)*((T+Q)/2)*(3*(T-Q)/2)=1 := by linear_combination 3*hq/4
  let g : ℝ × ℝ × ℝ → ℝ := fun a => 3*a.1+3*a.2.1+a.2.2-6
  have op : IsOpen (g ⁻¹' Set.Ioo u v) := isOpen_Ioo.preimage (by unfold g;fun_prop)
  have mem : ((-1:ℝ),(T+Q)/2,3*(T-Q)/2) ∈ g ⁻¹' Set.Ioo u v := by
    simp only [Set.mem_preimage,Set.mem_Ioo,g,T]
    constructor <;> linarith
  obtain ⟨S,A,D,C,k,row,e⟩ := approximate hn h4 h5 hm eq op mem (max K 0)
  have ns := abs_pos.mp (lt_of_le_of_lt (le_max_right ..) k)
  have hS : (S:ℝ)≠0 := by exact_mod_cast ns
  refine ⟨S,A,D,C,lt_of_le_of_lt (le_max_left ..) k,row,?_⟩
  rw [show (↑(error n S A D C):ℝ)/S =
      g ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(↑(N n C):ℝ)/S) by
    dsimp [g,error];push_cast;field_simp]
  exact e

#print axioms approximate
#print axioms window
end ThreeCubesResearch.Unscaled
