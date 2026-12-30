import Dec30NXCommonSaturated

/-! Duplicating every index keeps a split factor after any one row is removed. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis}
variable {n : ℤ} {p k : ℕ} [hp : Fact p.Prime]

def twice (U : ι → Eis) (i : ι × Bool) := U i.1

theorem twin (i : ι) (j : ι × Bool) :
    (U i).norm ∣ (others (twice U) j).norm := by
  rw [others,map_prod]
  have h : (i,!j.2)≠j := by
    intro e
    have d := congrArg Prod.snd e
    cases j with
    | mk l b => cases b <;> contradiction
  exact Finset.dvd_prod_of_mem (fun k => (twice U k).norm)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

theorem shifts_twice (U : ι → Eis) (p : ℕ) : shifts (twice U) p=shifts U p := by
  unfold shifts
  congr 1
  ext x
  simp [twice]

theorem doubled (a : ∀ i, Clean n (U i)) (w : k≠0) (j : ι) (i : (p:ℤ)∣(U j).norm) :
    Model n ((p:ℤ)^k) (fun u => (twice U u)^3) (fun _ => 1) := by
  let V : ι → Eis := fun t => U t^3
  have d : (p:ℤ)∣(V j).norm := by simp only [V,map_pow];exact dvd_pow i (by decide)
  have e : (p:ℤ)∣(whole (twice V)).norm := by
    rw [←unpack _ (j,true),map_mul]
    exact dvd_mul_of_dvd_left d _
  exact saturated (U:=twice V) (Clean.prod _ (fun t => (a t.1).pow _)) w e
    (fun t => d.trans (twin j t))

#print axioms shifts_twice
#print axioms doubled

end Common

end ThreeCubesResearch.NX
