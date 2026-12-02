import Residual646
import ResidualNormSmall

/-! A universal lower bound for the cube-free part of the residual attached
to any coordinate of a hypothetical integral representation of 114. -/

namespace ThreeCubesResearch.UnboundedResidual114

theorem greater_than_1000 {m : ℕ} {x y z u : ℤ} (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=114) (eq : z^3+(m:ℤ)*u^3=114) : 1000<m := by
  refine (ResidualNormSmall.cofactor free rep eq).resolve_left ?_
  rintro rfl
  exact Residual646.binomial z u eq

theorem each_coordinate {x y z : ℤ} (rep : x^3+y^3+z^3=114) :
    ∀ w ∈ [x,y,z], ∃ m : ℕ, ∃ u : ℤ, 1000<m ∧ u≠0 ∧ CubeFreeResidual.CubeFree m ∧
      w^3+(m:ℤ)*u^3=114 := by
  intro w member
  have nc : (114:ℤ)≠w^3 := by
    intro h
    have e : (w:ZMod 7)^3=114 := by exact_mod_cast congrArg (fun a:ℤ=>(a:ZMod 7)) h.symm
    exact (by decide +kernel : ∀ a : ZMod 7, a^3≠114) _ e
  obtain ⟨m,u,_,nu,free,eq⟩ := CubeFreeResidual.residual nc
  refine ⟨m,u,?_,nu,free,eq⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact greater_than_1000 (x:=y) (y:=z) free (by linear_combination rep) eq
  · exact greater_than_1000 (x:=x) (y:=z) free (by linear_combination rep) eq
  · exact greater_than_1000 free rep eq

end ThreeCubesResearch.UnboundedResidual114
