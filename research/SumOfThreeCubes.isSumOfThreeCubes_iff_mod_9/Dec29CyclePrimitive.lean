import Dec29CycleContent

/-! Primitivity of all three rows at an exact return. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

def Primitive (X : Vec ℤ) : Prop := ∀ p : ℕ, p.Prime →
  (p:ℤ)∣X.r → (p:ℤ)∣X.s → (p:ℤ)∣X.t → False

variable {n d y : ℤ} {X Y Z : Vec ℤ}

theorem prime_content (u : ¬3∣X.s)
    (a : (cycle n X Y Z).r=0) (b : (cycle n X Z Y).t=0)
    (f : (cycle n X Y Z).s=9*d) (g : (cycle n X Z Y).r=9*y) (c : IsCoprime d y) :
    Primitive X := by
  intro p hp r s t
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  obtain ⟨v,w⟩ := common (n:=n) (Y:=Y) (Z:=Z) r s t (by rw [a]; exact dvd_zero _)
    (by rw [b];exact dvd_zero _)
  rw [f] at v
  rw [g] at w
  have d₁ := pp.dvd_of_dvd_pow v
  have d₂ := pp.dvd_of_dvd_pow w
  obtain ⟨i,j,hij⟩ := c
  have k : (p:ℤ) ∣ (3:ℤ)^2 := by
    rw [show (3:ℤ)^2=i*(9*d)+j*(9*y) by linear_combination -9*hij]
    exact dvd_add (dvd_mul_of_dvd_right d₁ i) (dvd_mul_of_dvd_right d₂ j)
  have h : p∣3 := by exact_mod_cast pp.dvd_of_dvd_pow k
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
  subst p
  exact u s

theorem primitive_three (s : Shape X Y Z d) (u : ¬3∣d)
    (e : Equations n d X Y Z) (g : (cycle n X Z Y).r=9*y) (c : IsCoprime d y) :
    Primitive X ∧ Primitive Y ∧ Primitive Z := by
  have a := s.sX
  have b := s.sY
  have f := s.sZ
  refine ⟨prime_content (by omega) e.zero e.last e.target g c,?_,?_⟩
  · apply prime_content (n:=n) (Y:=Z) (Z:=X) (d:=d) (y:=y) (by omega)
    · rw [cyclic,e.zero]
    · rw [back,e.last]
    · rw [cyclic,e.target]
    · rw [back,g]
    exact c
  apply prime_content (n:=n) (Y:=X) (Z:=Y) (d:=d) (y:=y) (by omega)
  · rw [cyclic,cyclic,e.zero]
  · rw [back,back,e.last]
  · rw [cyclic,cyclic,e.target]
  · rw [back,back,g]
  exact c

theorem exact_primitive (j : Ramified n) (l : Lattice X Y Z) (e : Equations n 1 X Y Z) :
    Primitive X ∧ Primitive Y ∧ Primitive Z ∧ 9∣det X Y Z+3 := by
  have h : Tests n 1 0 X Y Z :=
    ⟨⟨l,Or.inl j⟩,zero_dvd_iff.mpr e.zero,zero_dvd_iff.mpr (sub_eq_zero.mpr e.target),
       zero_dvd_iff.mpr e.last⟩
  have s := h.det_shape j (by decide) (dvd_zero _)
  obtain ⟨x,y,hc⟩ := h.shape.output
  have a := imag n X Y Z
  rw [hc,e.zero] at a
  change 27*y=3*((cycle n X Z Y).r-0) at a
  have g : (cycle n X Z Y).r=9*y := by omega
  obtain ⟨r,t,w⟩ := primitive_three s (by decide) e g ⟨1,0,by ring⟩
  exact ⟨r,t,w,by simpa using s.volume⟩

#print axioms prime_content
#print axioms primitive_three
#print axioms exact_primitive

end ThreeCubesResearch.CycleGrid
