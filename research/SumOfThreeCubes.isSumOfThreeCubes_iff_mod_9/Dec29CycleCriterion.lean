import Dec29CycleRegular

/-! Three scalar equations equivalent to the integral lift when three divides the target exactly once. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

structure Equations (n d : ℤ) (X Y Z : Vec ℤ) : Prop where
  zero : (cycle n X Y Z).r=0
  target : (cycle n X Y Z).s=9*d
  last : (cycle n X Z Y).t=0

def Holds (n d : ℤ) := ∃ X Y Z, Lattice X Y Z ∧ Equations n d X Y Z

variable {n d : ℤ} {X Y Z : Vec ℤ} {P : Point ℤ}

theorem Equations.reconstruct (j : 3∣n) (l : Lattice X Y Z)
    (e : Equations n d X Y Z) :
    ∃ P : Point ℤ, P 3=d ∧ Project n (realPart X Y Z) (mode X Y Z) (scale 27 P) := by
  obtain ⟨b,hb⟩ := (lattice_iff.mp l).divides j
  have hc : col n X Y Z=⟨27*b.re,27*b.im⟩ := by
    rw [col,hb,show (27:Eis)=((27:ℤ):Eis) by simp]
    apply QuadraticAlgebra.ext <;> simp
  let W := pole n X Y Z
  let Q : Point ℤ := ![27*b.re,27*b.im,-W.r,27*d]
  have a : Project n (realPart X Y Z) (mode X Y Z) Q := by
    constructor
    · change pole n X Y Z=_
      apply Vec.ext
      · simp [Q,H,W]
      · rw [forward,e.target]
        simp [Q,H]
        ring
      rw [reverse,e.last]
      rfl
    · exact hc
    have v := balance n X Y Z
    rw [hc,e.zero] at v
    exact sub_eq_zero.mp (v.trans (mul_zero _))
  have w := a.sound
  change (27*b.re)^3+(27*b.im)^3+(-W.r)^3=n*(27*d)^3 at w
  have dz : (27:ℤ) ∣ -W.r := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    refine ⟨n*d^3-b.re^3-b.im^3,?_⟩
    linear_combination w
  obtain ⟨z,hz⟩ := dz
  refine ⟨![b.re,b.im,z,d],rfl,?_⟩
  have t : scale (27:ℤ) ![b.re,b.im,z,d]=Q := by
    funext i
    fin_cases i <;> simp [scale,Q,hz]
  rw [t]
  exact a

theorem from_project (j : Ramified n) {A : Vec ℤ} {B : Vec Eis}
    (h : Project n A B (scale 27 P)) :
    ∃ X Y Z, Lattice X Y Z ∧ Equations n (P 3) X Y Z ∧
      realPart X Y Z=A ∧ mode X Y Z=B := by
  obtain ⟨U,rfl⟩ := real_of_norm j (U:=A) (by
    rw [h.balance,S_scale]; exact dvd_mul_right ..)
  have u : Regular B := by
    apply regular_of_norm j
    rw [h.col,C_scale]
    norm_num
  obtain ⟨X,Y,Z,l,a,b⟩ := inverse U B u
  refine ⟨X,Y,Z,l,?_,a,b⟩
  have p : pole n X Y Z=H (scale 27 P) := by rw [pole,a,b,h.row]
  have k := forward n X Y Z
  have t := reverse n X Y Z
  rw [p] at k t
  have m := balance n X Y Z
  rw [a,h.balance,col,b,h.col] at m
  simp only [S,C,H,scale] at m k t
  constructor <;> omega

theorem holds_iff (j : Ramified n) :
    Holds n d ↔ ∃ P : Point ℤ, P 3=d ∧ AtScale n 27 P := by
  constructor
  · rintro ⟨X,Y,Z,l,e⟩
    obtain ⟨P,hp,g⟩ := e.reconstruct j.1 l
    exact ⟨P,hp,_,_,g⟩
  rintro ⟨P,rfl,A,B,e⟩
  obtain ⟨X,Y,Z,l,h,_,_⟩ := from_project j e
  exact ⟨X,Y,Z,l,h⟩

theorem Holds.sound (j : 3∣n) (h : Holds n d) :
    SumOfThreeCubes.IsSumOfThreeCubes (n*d^3) := by
  obtain ⟨X,Y,Z,l,e⟩ := h
  obtain ⟨P,rfl,a⟩ := e.reconstruct j l
  have t := a.sound
  unfold On scale at t
  refine ⟨P 0,P 1,P 2,?_⟩
  apply mul_left_cancel₀ (show (27:ℤ)^3 ≠ 0 by decide)
  linear_combination -t

theorem exact_level (j : 3∣n) (h : Holds n 1) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by simpa using h.sound j

#print axioms Equations.reconstruct
#print axioms from_project
#print axioms holds_iff
#print axioms exact_level

end ThreeCubesResearch.CycleGrid
