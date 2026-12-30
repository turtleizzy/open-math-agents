import Dec30SecReduce

/-! Residue classes modulo seventeen missed by all six orderings. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 2000000
abbrev F := ZMod 17
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def Six {R : Type*} (f : R → R → R → Prop) (x y u : R) : Prop :=
  f x y u ∧ f x u y ∧ f y x u ∧ f y u x ∧ f u x y ∧ f u y x

def Excluded (n x y u : F) : Prop :=
  x+y≠0 ∧ top (x+y) u≠0 ∧
    ∀ z w : F, z^3=n*w → refined n (x+y) (x-y) u z w≠0

theorem zero_class : Six (Excluded 0) 1 3 5 := by
  unfold Six Excluded
  decide +kernel

theorem unit_class : Six (Excluded 14) 1 2 11 := by
  unfold Six Excluded
  decide +kernel

theorem scale {d n x y u : F} (hd : d≠0) (h : Excluded n x y u) :
    Excluded (d^3*n) (d*x) (d*y) (d*u) := by
  obtain ⟨hs,ht,hr⟩ := h
  refine ⟨by rw [← mul_add];exact mul_ne_zero hd hs,?_,?_⟩
  · rw [show top (d*x+d*y) (d*u)=d^3*top (x+y) u by unfold top;ring]
    exact mul_ne_zero (pow_ne_zero 3 hd) ht
  intro z w he
  have hz : (z/d)^3=n*w := by
    rw [div_pow,he]
    field_simp
  have hv : refined (d^3*n) (d*x+d*y) (d*x-d*y) (d*u) z w =
      d^3*refined n (x+y) (x-y) u (z/d) w := by
    unfold refined tail top
    field_simp
  rw [hv]
  exact mul_ne_zero (pow_ne_zero 3 hd) (hr _ _ hz)

theorem supply (n : F) : ∃ x y u : F, x≠0 ∧
    x^3+y^3+u^3=n ∧ Six (Excluded n) x y u := by
  by_cases hn : n=0
  · subst n
    exact ⟨1,3,5,by decide +kernel,by decide +kernel,zero_class⟩
  have e : ∀ v : F, v≠0 → ∃ d : F, d≠0 ∧ d^3*14=v := by decide +kernel
  obtain ⟨d,hd,rfl⟩ := e n hn
  obtain ⟨a,b,c,f,g,h⟩ := unit_class
  refine ⟨d*1,d*2,d*11,by simpa using hd,?_,scale hd a,scale hd b,scale hd c,scale hd f,
    scale hd g,scale hd h⟩
  rw [show (14:F)=1^3+2^3+11^3 by decide +kernel]
  ring

#print axioms supply

end ThreeCubesResearch.SecantMap
