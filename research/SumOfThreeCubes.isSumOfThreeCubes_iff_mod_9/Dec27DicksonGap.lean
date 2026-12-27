import Dec27DicksonDirection
import Mathlib.Analysis.Real.Sqrt

/-! At every admissible nonzero level, the normalized sum error can be put
in any real interval. The remaining difficulty concerns its absolute size. -/

namespace ThreeCubesResearch.Dickson
open Filter
variable {n m : ℤ}

theorem defect_window (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    (K : ℤ) {u v : ℝ} (hu : u<v) :
    ∃ S x y z : ℤ, K < |S| ∧ Row n m S x y z ∧
      (↑(x+y+z-2*S):ℝ)/S ∈ Set.Ioo u v := by
  let T := (u+v)/2+3
  let Q := Real.sqrt (T^2+4/3)
  have hq : Q^2=T^2+4/3 := Real.sq_sqrt (by positivity)
  have eq : 3*(-1:ℝ)*((T+Q)/2)*((T-Q)/2)=1 := by linear_combination 3*hq/4
  let g : ℝ × ℝ × ℝ → ℝ := fun a => a.1+a.2.1+a.2.2-2
  have op : IsOpen (g ⁻¹' Set.Ioo u v) := isOpen_Ioo.preimage (by unfold g;fun_prop)
  have mem : ((-1:ℝ),(T+Q)/2,(T-Q)/2) ∈ g ⁻¹' Set.Ioo u v := by
    simp only [Set.mem_preimage,Set.mem_Ioo,g,T]
    constructor <;> linarith
  obtain ⟨S,x,y,z,k,row,e⟩ := approximate hn h4 h5 hm eq op mem (max K 0)
  have ns := abs_pos.mp (lt_of_le_of_lt (le_max_right ..) k)
  have hS : (S:ℝ)≠0 := by exact_mod_cast ns
  refine ⟨S,x,y,z,lt_of_le_of_lt (le_max_left ..) k,row,?_⟩
  rw [show (↑(x+y+z-2*S):ℝ)/S=g ((x:ℝ)/S,(y:ℝ)/S,(z:ℝ)/S) by
    dsimp [g];push_cast;field_simp]
  exact e

theorem relative (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    (K : ℤ) (D : ℤ) (hd : 0<D) :
    ∃ S x y z : ℤ, K < |S| ∧ Row n m S x y z ∧
      0 < |x+y+z-2*S| ∧ D*|x+y+z-2*S| < |S| := by
  have h : 0 < (D:ℝ) := by exact_mod_cast hd
  obtain ⟨S,x,y,z,k,row,lo,hi⟩ := defect_window hn h4 h5 hm K
    (by positivity : (0:ℝ)<1/D)
  have ns : (S:ℝ)≠0 := by intro e;rw [e,div_zero] at lo;exact lo.false
  have lt := (abs_of_pos lo).trans_lt hi
  rw [abs_div] at lt
  have he := (div_lt_div_iff₀ (abs_pos.mpr ns) h).mp lt
  rw [one_mul,mul_comm] at he
  have ne : (↑(x+y+z-2*S):ℝ) ≠ 0 := by intro e;rw [e,zero_div] at lo;exact lo.false
  exact ⟨S,x,y,z,k,row,abs_pos.mpr (by exact_mod_cast ne),by exact_mod_cast he⟩

#print axioms defect_window
#print axioms relative
end ThreeCubesResearch.Dickson
