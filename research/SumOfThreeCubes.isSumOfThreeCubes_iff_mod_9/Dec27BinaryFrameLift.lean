import Dec27BinaryRotate
import Dec27BinaryLift

/-! Lift a transverse solution at level zero across the nilpotent level n. -/

namespace ThreeCubesResearch.BinaryFamily.Rotate
open Lift

variable {R : Type*} [CommRing R] {n a b c d U z t₀ : R}

def slope (a b U z : R) := -3*a^2*b*U+2*(a^3-2*b^3)*z

theorem parameter (c d : R) (hn : IsNilpotent n) (ht : lin a b U z t₀=0)
    (hs : IsUnit (slope a b U z)) :
    ∃ T : R → R, Stable n T ∧ ∀ r, reduce n (T r)=reduce n t₀ ∧
      lin a b U z (T r)+n*lin (r*c) (r*d) U z (T r)=
        6*n*j a b (r*c) (r*d)*(r*c+r*d*T r) := by
  let u := slope a b U z
  let f := fun r => u*t₀+n*r^2*(6*j a b c d*c)+n*r^3*(-lin c d U z 0)
  let g := fun r => u+n*r^2*(-6*j a b c d*d)+n*r^3*slope c d U z
  have hf : Stable n f := Stable.linear _ _ _ _
  have hg : Stable n g := Stable.linear _ _ _ _
  obtain ⟨T,hT,he⟩ := hf.solve hg (Stable.lift _ _ _ _ hn hs)
  refine ⟨T,hT,fun r => ⟨?_,?_⟩⟩
  · have eq := congrArg (reduce n) (he r)
    apply (hs.map (reduce n)).mul_right_inj.mp
    simpa [f,g,u] using eq
  · have eq := he r
    unfold f g u slope lin j at eq
    unfold lin at ht
    unfold lin j
    linear_combination eq+ht

theorem frameLift (hn : IsNilpotent n) (ht : lin a b U z t₀=0)
    (hs : IsUnit (slope a b U z))
    (hm : IsUnit (3*j a b c d*mark a b U z t₀))
    (hc : IsUnit (2*cubic a b t₀)) :
    ∃ r t, Frame n a b (r*c) (r*d) U z t ∧ IsUnit r ∧ reduce n t=reduce n t₀ := by
  obtain ⟨T,hT,he⟩ := parameter c d hn ht hs
  let f := fun r => 2*(cubic a b (T r)+n*r^3*cubic c d (T r))
  let g := fun r => 3*j a b c d*mark a b U z (T r)
  have hf : Stable n f := by
    intro I x y h
    have h3 := Stable.pow n 3 I x y h
    simp only [map_mul,map_pow] at h3
    simp only [f,cubic,map_mul,map_add,map_sub,map_pow,hT I x y h,h3]
  have hg : Stable n g := by
    intro I x y h
    simp only [g,mark,X,Y,map_mul,map_add,map_sub,map_pow,hT I x y h]
  have gu (r : R) : IsUnit (g r) := by
    apply unit_of_eq hn _ hm
    simp only [g,mark,X,Y,map_mul,map_add,map_sub,map_pow,(he r).1]
  obtain ⟨F,hF,hFg⟩ := hf.solve hg gu
  obtain ⟨r,hr⟩ := hF.fixed hn
  have eq := hFg r
  rw [hr] at eq
  have fu : IsUnit (f r) := by
    apply unit_of_eq hn _ hc
    simp [f,cubic,(he r).1]
  have ru : IsUnit r := (IsUnit.mul_iff.mp (eq.symm ▸ fu : IsUnit (g r*r))).2
  refine ⟨r,T r,⟨?_,(he r).2⟩,ru,(he r).1⟩
  unfold f g j cubic at eq
  unfold j cubic
  linear_combination -eq

#print axioms frameLift

end ThreeCubesResearch.BinaryFamily.Rotate
