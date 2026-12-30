import Dec30NXCommonRegular

/-! The simultaneous square estimate supplies regular models beyond the uniform cutoff. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis}
variable {n : ℤ} {p k r : ℕ} [hp : Fact p.Prime] {Z : Eis}

def shifts (U : ι → Eis) (p : ℕ) : Finset (ZMod p) :=
  insert 1 (Finset.univ.image fun i => ((U i).norm:ZMod p))

theorem norm_component (p : ℕ) (U : ι → Eis) (Z : Eis) (i : ι) :
    ((whole U*Z).norm:ZMod p)=(U i).norm*((others U i*Z).norm:ZMod p) := by
  rw [←unpack U i,mul_assoc,map_mul]
  push_cast
  rfl

theorem line_norm {t W : ZMod p} (q : 4<p) (e : 4*W=1+3*t^2) :
    ((line ((1+t)/2).valMinAbs).norm:ZMod p)=W := by
  rw [line_formula]
  push_cast
  have i := gt_two q
  have j := (Step.units q).1
  field_simp
  linear_combination -e

theorem ordinary (q : 4<p) (u : IsCoprime n (p:ℤ)) (w : k≠0)
    (a : ∀ i, IsCoprime (U i).norm (p:ℤ)) (b : (shifts U p).card≤r)
    (l : Step.cutoff r (3*r)<p) : Model n ((p:ℤ)^k) U (fun i => (U i).norm) := by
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
  obtain ⟨Z,i,j⟩ := Sync.quotient ((whole_unit a).pow_right (n:=k)) u₀.pow_right
  have m := dvd_pow_self (p:ℤ) w
  have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (i.norm.of_dvd m)).trans o
  refine regular (goal:=fun i => (U i).norm) q u w (restrict j (dvd_refl _) m)
    (by simpa [X₀,mark,line] using i.mark'.symm) d (by rw [h]; ring) ?_
  intro y
  obtain ⟨s,t',e'⟩ := f ((U y).norm:ZMod p)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  rw [←h,norm_component p U Z y,mul_left_comm] at e'
  have x := mul_left_cancel₀ (cast_of_prime (a y)) e'
  exact ⟨3*s,mul_ne_zero (Step.units q).2 t',by linear_combination -3*x⟩

#print axioms ordinary

end Common

end ThreeCubesResearch.NX
