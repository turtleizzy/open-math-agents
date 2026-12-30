import Dec30NXCommonBase

/-! Regular models for the homogeneous rows normalized by their own marks. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis}
variable {n : ℤ} {p k r : ℕ} [hp : Fact p.Prime] {Z : Eis}

theorem ordinary_cube (q : 4<p) (u : IsCoprime n (p:ℤ)) (w : k≠0)
    (a : ∀ i, IsCoprime (U i).norm (p:ℤ)) (b : (shifts U p).card≤r)
    (l : Step.cutoff r (3*r)<p) : Model n ((p:ℤ)^k) (fun i => U i^3) (fun _ => 1) := by
  have v : ∀ t ∈ shifts U p, t≠0 := by
    intro t j
    rcases Finset.mem_insert.mp j with rfl|g
    · exact one_ne_zero
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g
    exact cast_of_prime (a i)
  obtain ⟨z,d,e,f⟩ := Step.discriminants (n:ZMod p) v b q l
  obtain ⟨t,_,g⟩ := f 1 (Finset.mem_insert_self _ _)
  rw [one_pow,one_mul] at g
  let X₀ := line ((1+t)/2).valMinAbs
  have o : (X₀.norm:ZMod p)=(n:ZMod p)-z^3 := line_norm q g
  have u₀ := prime_of_cast (o ▸ e : (X₀.norm:ZMod p)≠0)
  let V : ι → Eis := fun i => U i^3
  have yv (i : ι) : IsCoprime (V i).norm (p:ℤ) := by
    simp only [V,map_pow]
    exact (a i).pow_left
  obtain ⟨Z,i,j⟩ := Sync.quotient ((whole_unit yv).pow_right (n:=k)) u₀.pow_right
  have m := dvd_pow_self (p:ℤ) w
  have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (i.norm.of_dvd m)).trans o
  refine regular (goal:=fun _ => 1) q u w (restrict j (dvd_refl _) m)
    (by simpa [X₀,mark,line] using i.mark'.symm) d (by rw [h]; ring) ?_
  intro y
  obtain ⟨s,t',e'⟩ := f ((U y).norm:ZMod p)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  rw [←h,norm_component p V Z y] at e'
  have du := cast_of_prime (a y)
  have vg : ((V y).norm:ZMod p)=((U y).norm:ZMod p)^3 := by simp [V]
  rw [vg] at e'
  refine ⟨3*s/(U y).norm,div_ne_zero (mul_ne_zero (Step.units q).2 t') du,?_⟩
  change (3*s/(U y).norm)^2=3*(4*((others V y*Z).norm:ZMod p)-((1:ℤ):ZMod p)^2)
  push_cast
  field_simp
  apply mul_left_cancel₀ du
  linear_combination -3*e'

#print axioms ordinary_cube

end Common

end ThreeCubesResearch.NX
