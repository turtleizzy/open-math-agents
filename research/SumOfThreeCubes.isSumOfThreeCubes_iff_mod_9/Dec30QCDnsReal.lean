import Dec30QCDnsStep
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue

/-! Every open interval contains a limit of the chosen rational slopes. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

open Set Filter Topology

variable {lo hi : ℝ}

theorem has_cube (y : ℝ) : ∃ x : ℝ, x^3=y := by
  let t := |y|+1
  have a : 1 ≤ t := by unfold t; linarith [abs_nonneg y]
  have b : t ≤ t^3 := by simpa using pow_le_pow_right₀ a (by decide : 1 ≤ 3)
  have e : y ∈ Icc ((-t)^3) (t^3) := by
    have c : |y| < t := by unfold t; linarith
    constructor <;> nlinarith [le_abs_self y,neg_le_abs y]
  obtain ⟨x,_,f⟩ := intermediate_value_Icc (by linarith : -t ≤ t)
    (f:=fun x : ℝ => x^3) (by fun_prop) e
  exact ⟨x,f⟩

theorem target (nz : n ≠ 0) (e : lo < hi) :
    ∃ c d : ℤ, 0 < d ∧ (n:ℝ)/3*((c:ℝ)/d)^3 ∈ Ioo lo hi := by
  let f : ℝ → ℝ := fun x => (n:ℝ)/3*x^3
  have o : IsOpen (f ⁻¹' Ioo lo hi) := isOpen_Ioo.preimage (by unfold f; fun_prop)
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast nz
  obtain ⟨x,hx⟩ := has_cube (3*((lo+hi)/2)/n)
  have fx : f x=(lo+hi)/2 := by unfold f; rw [hx]; field_simp
  have ne' : (f ⁻¹' Ioo lo hi).Nonempty := by
    refine ⟨x,?_⟩
    rw [mem_preimage,fx]
    constructor <;> linarith
  obtain ⟨r,t⟩ := Rat.denseRange_cast.exists_mem_open o ne'
  rw [mem_preimage,Rat.cast_def] at t
  exact ⟨r.num,r.den,by exact_mod_cast r.den_pos,by simpa [f] using t⟩

noncomputable def frac (n u v c d : ℤ) (r : ℝ) :=
  ((n:ℝ)*(((u:ℝ)+c*r)^3+(n:ℝ)^2*v^3))/(3*(1+(d:ℝ)*r)^3)

theorem scaled (n u v c d : ℤ) {x : ℝ} (hx : x ≠ 0) :
    frac n u v c d x =
      (n:ℝ)*(((c:ℝ)+u/x)^3+(n:ℝ)^2*(v/x)^3)/(3*((d:ℝ)+1/x)^3) := by
  unfold frac
  rw [show (c:ℝ)+u/x=(u+c*x)/x by field_simp; ring,
    show (d:ℝ)+1/x=(1+d*x)/x by field_simp; ring]
  simp only [div_pow,←mul_div_assoc,←add_div]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 3 hx)]


theorem near (u v : ℤ) (hd : 0 < d)
    (e : (n:ℝ)/3*((c:ℝ)/d)^3 ∈ Ioo lo hi) :
    ∃ K : ℕ, ∀ w : ℤ, (K:ℤ) < w → frac n u v c d w ∈ Ioo lo hi := by
  let f : ℝ → ℝ := fun y =>
    (n:ℝ)*(((c:ℝ)+u*y)^3+(n:ℝ)^2*(v*y)^3)/(3*((d:ℝ)+y)^3)
  have p : f 0=(n:ℝ)/3*((c:ℝ)/d)^3 := by
    have : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [f]
    field_simp
  have v₀ : ContinuousAt f 0 := by
    have : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold f
    fun_prop (disch := simp [this])
  have lim : Tendsto (fun x : ℝ => f x⁻¹) atTop (𝓝 (f 0)) :=
    v₀.tendsto.comp tendsto_inv_atTop_zero
  rw [←p] at e
  have v' := lim.eventually (isOpen_Ioo.mem_nhds e)
  obtain ⟨B,hB⟩ := eventually_atTop.mp v'
  obtain ⟨K,hK⟩ := exists_nat_gt B
  refine ⟨K,?_⟩
  intro w hw
  have v₁ : (K:ℝ) < w := by exact_mod_cast hw
  have v₂ : (w:ℝ) ≠ 0 := ne_of_gt ((Nat.cast_nonneg K).trans_lt v₁)
  have t := hB (w:ℝ) (hK.trans v₁).le
  rw [scaled n u v c d v₂]
  simpa only [f,div_eq_mul_inv,one_mul,mem_Ioo] using t

#print axioms near

#print axioms has_cube
#print axioms target
#print axioms scaled

end Dns

end ThreeCubesResearch.QC
