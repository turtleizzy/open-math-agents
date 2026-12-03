import Mathlib

/-! Every saturated radial plane through the prescribed denominator-two
point at level 114 is disjoint from the integral triples at that level. -/
namespace ThreeCubesResearch.HalfPointRadialPlanes

theorem scale_residue {I J a b n x y z : ℤ} (bez : a*I+b*J=1)
    (level : x^3+y^3+z^3=n) (plane : J*z=I*(x+y)) :
    ∃ d : ℤ, d ∣ n ∧ J ∣ n-(I*d)^3 := by
  let d := a*z+b*(x+y)
  have sum : J*d=x+y := by
    dsimp [d]
    linear_combination a*plane+(x+y)*bez
  have third : I*d=z := by
    dsimp [d]
    linear_combination -b*plane+z*bez
  have fact : n=(J*d)*(x^2-x*y+y^2)+(I*d)^3 := by
    rw [sum,third,← level]
    ring
  refine ⟨d, ⟨J*(x^2-x*y+y^2)+I^3*d^2,?_⟩, ⟨d*(x^2-x*y+y^2),?_⟩⟩ <;>
    rw [fact] <;> ring

set_option maxRecDepth 8192 in
private theorem residue_table (d : ℤ) (hd : d ∣ 114) :
    ¬ (-69880621:ℤ) ∣ 114-(55956937*d)^3 ∧
    ¬ (308597:ℤ) ∣ 114-(-14232281*d)^3 ∧
    ¬ (10431164:ℤ) ∣ 114-(-13912085*d)^3 := by
  have bound : d.natAbs ≤ 114 :=
    Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.2 hd)
  have range : -114 ≤ d ∧ d ≤ 114 := by cases d <;> simp_all <;> omega
  have table : ∀ k : Fin 229, let h : ℤ := (k.val:ℤ)-114
      h ∣ 114 →
        (¬ (-69880621:ℤ) ∣ 114-(55956937*h)^3) ∧
        (¬ (308597:ℤ) ∣ 114-(-14232281*h)^3) ∧
        (¬ (10431164:ℤ) ∣ 114-(-13912085*h)^3) := by decide
  let k : Fin 229 := ⟨(d+114).toNat,by omega⟩
  have hk : (k.val:ℤ)-114=d := by dsimp [k]; omega
  simpa only [hk] using table k (by simpa only [hk] using hd)

theorem three_planes (x y z : ℤ) (level : x^3+y^3+z^3=114) :
    (-69880621)*x ≠ 55956937*(y+z) ∧
    308597*y ≠ (-14232281)*(z+x) ∧
    10431164*z ≠ (-13912085)*(x+y) := by
  constructor
  · intro h
    obtain ⟨d,hd,hr⟩ := scale_residue (a:=-23284923) (b:=-18645412)
      (by norm_num) (by linear_combination level : y^3+z^3+x^3=114) h
    exact (residue_table d hd).1 hr
  constructor
  · intro h
    obtain ⟨d,hd,hr⟩ := scale_residue (a:=-14919) (b:=-688054)
      (by norm_num) (by linear_combination level : z^3+x^3+y^3=114) h
    exact (residue_table d hd).2.1 hr
  · intro h
    obtain ⟨d,hd,hr⟩ := scale_residue (a:=17087) (b:=22789) (by norm_num) level h
    exact (residue_table d hd).2.2 hr

theorem marked_numerators :
    (55956937:ℤ)^3+(-14232281)^3+(-55648340)^3=114*2^3 ∧
    (-69880621:ℤ)*55956937=55956937*((-14232281)+(-55648340)) ∧
    (308597:ℤ)*(-14232281)=(-14232281)*((-55648340)+55956937) ∧
    (10431164:ℤ)*(-55648340)=(-13912085)*(55956937+(-14232281)) := by norm_num

#print axioms scale_residue
#print axioms three_planes
#print axioms marked_numerators
end ThreeCubesResearch.HalfPointRadialPlanes
