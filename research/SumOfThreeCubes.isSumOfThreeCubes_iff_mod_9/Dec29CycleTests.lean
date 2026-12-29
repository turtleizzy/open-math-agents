import Dec29CycleOne

/-! The same three scalar tests for every signed level, at finite precision or exactly. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

/-- The power basis is enough except at levels with 3-adic valuation one. -/
structure Allowed (n : ℤ) (X Y Z : Vec ℤ) : Prop extends Lattice X Y Z where
  extra : Ramified n ∨ (3:Eis) ∣ (mode X Y Z).t

/-- Modulus zero means equality. -/
structure Tests (n d m : ℤ) (X Y Z : Vec ℤ) : Prop where
  shape : Allowed n X Y Z
  r : m ∣ (cycle n X Y Z).r
  s : m ∣ (cycle n X Y Z).s-9*d
  t : m ∣ (cycle n X Z Y).t

def Pass (n d m : ℤ) := ∃ X Y Z, Tests n d m X Y Z

variable {n d m : ℤ} {X Y Z : Vec ℤ} {B : Vec Eis}

theorem regular_of_triple (B : Vec Eis) : Regular (sc 3 B) := by
  refine ⟨dvd_mul_right ..,dvd_mul_right ..,(rho_dvd _).mpr ?_⟩
  simp only [sc,triple]
  omega

theorem norm_div (h : Regular B) (j : Ramified n ∨ (3:Eis)∣B.t) :
    (27:Eis)∣N (n:Eis) B := by
  rcases j with a | w
  · exact h.divides a.1
  obtain ⟨x,hx⟩ := h.r
  obtain ⟨y,hy⟩ := h.s
  obtain ⟨z,hz⟩ := w
  rw [show B=sc 3 ⟨x,y,z⟩ by exact Vec.ext hx hy hz,norm_sc]
  norm_num

theorem Allowed.output (a : Allowed n X Y Z) :
    ∃ x y : ℤ, col n X Y Z=⟨27*x,27*y⟩ := by
  obtain ⟨b,hb⟩ := norm_div (lattice_iff.mp a.toLattice) a.extra
  refine ⟨b.re,b.im,?_⟩
  rw [col,hb,show (27:Eis)=((27:ℤ):Eis) by simp]
  apply QuadraticAlgebra.ext <;> simp

theorem Tests.row (h : Tests n d m X Y Z) :
    m ∣ (pole n X Y Z).s - 27*d ∧ m ∣ (pole n X Y Z).t := by
  rw [forward,reverse,show 3*(cycle n X Y Z).s-27*d=3*((cycle n X Y Z).s-9*d) by ring]
  exact ⟨dvd_mul_of_dvd_right h.s _,dvd_mul_of_dvd_right h.t _⟩

theorem Tests.sum (h : Tests n d m X Y Z) :
    m ∣ N n (realPart X Y Z)-((col n X Y Z).re+(col n X Y Z).im) := by
  rw [balance]
  exact dvd_mul_of_dvd_right h.r _

theorem Pass.hard (j : Ramified n) : Pass n d 0 ↔ Holds n d := by
  constructor
  · rintro ⟨X,Y,Z,h⟩
    exact ⟨X,Y,Z,h.shape.toLattice,(zero_dvd_iff.mp h.r),
      sub_eq_zero.mp (zero_dvd_iff.mp h.s),zero_dvd_iff.mp h.t⟩
  rintro ⟨X,Y,Z,l,e⟩
  exact ⟨X,Y,Z,⟨l,Or.inl j⟩,zero_dvd_iff.mpr e.zero,
    zero_dvd_iff.mpr (sub_eq_zero.mpr e.target),zero_dvd_iff.mpr e.last⟩

#print axioms Allowed.output
#print axioms Pass.hard

end ThreeCubesResearch.CycleGrid
