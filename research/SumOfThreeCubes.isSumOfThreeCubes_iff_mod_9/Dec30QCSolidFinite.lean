import Dec30QCSolidPool
import Mathlib.Data.Int.Interval

/-! Finiteness of the twist pool depends only on the level and prescribed modulus. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

private theorem eis_box (k : ℤ) :
    {a : Eis | |a.re| ≤ k ∧ |a.im| ≤ k}.Finite := by
  have f := Set.finite_Icc (-k) k
  apply Set.Finite.of_injOn (f:=fun a : Eis => (a.re,a.im)) _ _ (f.prod f)
  · intro a h
    exact ⟨abs_le.mp h.1,abs_le.mp h.2⟩
  · intro a _ b _ e
    exact QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

private theorem small_norm (k : ℤ) :
    {a : Eis | 0 < a.norm ∧ a.norm ≤ k}.Finite := by
  apply (eis_box (2*k)).subset
  intro a h
  obtain ⟨h₁,h₂⟩ := h
  rw [norm_formula] at h₁ h₂
  have k₀ : 1 ≤ k := by omega
  have a₁ : 3*a.re^2 ≤ 4*k := by nlinarith [sq_nonneg (a.re-2*a.im)]
  have a₂ : 3*a.im^2 ≤ 4*k := by nlinarith [sq_nonneg (a.im-2*a.re)]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [mul_nonneg
    (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)]

private theorem vec_box (k : ℤ) : {R : Vec Eis | Box k R}.Finite := by
  have f := eis_box (6*k)
  apply Set.Finite.of_injOn (f:=fun R : Vec Eis => (R.r,R.s,R.t)) _ _ (f.prod (f.prod f))
  · intro R h
    obtain ⟨u,v,w,x,y,z⟩ := h
    refine ⟨⟨?_,v⟩,⟨?_,?_⟩,?_,?_⟩ <;> dsimp only <;> rw [abs_le] <;> omega
  · intro a _ b _ e
    exact Vec.ext (congrArg Prod.fst e) (congrArg (fun j => j.2.1) e)
      (congrArg (fun j => j.2.2) e)

private theorem finitely {α : Type*} {s : Set α} (h : s.Finite)
    (p : α → Eis → Prop) (h₁ : ∀ a ∈ s, {b | p a b}.Finite) :
    {b | ∃ a ∈ s, p a b}.Finite := by
  apply (h.biUnion (t:=fun a => {b | p a b}) h₁).subset
  rintro b ⟨a,ha,hb⟩
  exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hb⟩⟩

theorem pool_finite (n M : ℤ) : {q : Eis | Pool n M q}.Finite := by
  let k := fun q₀ : Eis => q₀.norm*(M*q₀.norm)
  let sol := fun (q₀ : Eis) (R : Vec Eis) (t : ℤ) (q : Eis) =>
    (q₀.norm:Eis)^3*q=(form n R).val (k q₀*t)*q₀
  suffices {q : Eis | ∃ q₀ ∈ {a : Eis | 0 < a.norm ∧ a.norm ≤ twistBound n},
      ∃ R ∈ {S : Vec Eis | Box (k q₀) S},
      ∃ t ∈ Set.Ico 0 |(form n R).det|, sol q₀ R t q}.Finite by
    apply this.subset
    rintro q ⟨q₀,R,t,h₁,h₂,h₃,h₄,h₅,e⟩
    exact ⟨q₀,⟨h₁,h₂⟩,R,h₃,t,⟨h₄,h₅⟩,e⟩
  apply finitely (small_norm (twistBound n))
  intro q₀ h₀
  apply finitely (vec_box (k q₀))
  intro R _
  apply finitely (Set.finite_Ico _ _)
  intro t _
  apply Set.Subsingleton.finite
  intro a ha b hb
  exact mul_left_cancel₀ (pow_ne_zero 3 (Int.cast_ne_zero.mpr h₀.1.ne' :
    (q₀.norm:Eis) ≠ 0)) (Eq.trans ha (Eq.symm hb))

#print axioms pool_finite

end Flag.Solid

end ThreeCubesResearch.QC
