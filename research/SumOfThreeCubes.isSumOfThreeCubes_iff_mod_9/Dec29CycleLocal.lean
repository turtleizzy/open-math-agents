import Dec29CycleRows

/-! The cyclic system is soluble at all finite moduli for exactly the allowed residue classes. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable {n m x y : ℤ} {A U : Vec ℤ} {B : Vec Eis}

private theorem extract {m a b : ℤ} (h : 27*m ∣ a-27*b) : 27∣a := by
  obtain ⟨c,hc⟩ := h
  exact ⟨b+m*c,by linear_combination hc⟩

theorem Rows.decode (h : Rows n 27 (27*m) A B x y) (j : Ramified n) :
    (∃ U, A=sc 3 U) ∧ Regular B := by
  have r := extract h.real
  have t := extract h.imag
  refine ⟨real_of_norm j (extract h.sum),regular_of_norm j ?_⟩
  obtain ⟨a,ha⟩ := r
  obtain ⟨b,hb⟩ := t
  refine ⟨⟨a,b⟩,?_⟩
  rw [show (27:Eis)=((27:ℤ):Eis) by simp]
  apply QuadraticAlgebra.ext <;> simp [ha,hb]

theorem Rows.make (h : Rows n 27 (27*m) (sc 3 U) B x y)
    (r : Regular B) (j : Ramified n ∨ (3:Eis)∣B.t) : Pass n 1 m := by
  obtain ⟨X,Y,Z,l,u,b⟩ := inverse U B r
  have e : pole n X Y Z=mul n (sc 3 U) (factor n B) := by rw [pole,u,b]
  have v : col n X Y Z=N (n:Eis) B := by rw [col,b]
  refine ⟨X,Y,Z,⟨l,by rw [b];exact j⟩,?_,?_,?_⟩
  · have f := balance n X Y Z
    rw [u,v] at f
    obtain ⟨a,ha⟩ := h.sum
    obtain ⟨p,hp⟩ := h.real
    obtain ⟨q,hq⟩ := h.imag
    refine ⟨3*(a-p-q),?_⟩
    apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
    linear_combination ha-hp-hq-f
  · have f := forward n X Y Z
    rw [e] at f
    obtain ⟨a,ha⟩ := h.linear
    refine ⟨9*a,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination ha-f
  have f := reverse n X Y Z
  rw [e] at f
  obtain ⟨a,ha⟩ := h.square
  refine ⟨9*a,?_⟩
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination ha-f

theorem local_pass (g : Good n) (M : ℕ) (h : M≠0) : Pass n 1 M := by
  have nz : 27*M≠0 := mul_ne_zero (by decide) h
  by_cases j : Ramified n
  · obtain ⟨A,B,x,y,e⟩ := integral_rows ((uniform_iff n).mpr g (27*M) nz)
    rw [Nat.cast_mul,Nat.cast_ofNat] at e
    obtain ⟨⟨U,rfl⟩,r⟩ := e.decode j
    exact e.make r (Or.inl j)
  obtain ⟨A,B,x,y,e⟩ := integral_rows (local_one.mpr ⟨g,j⟩ (27*M) nz)
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  exact e.scale.make (regular_of_triple B) (Or.inr (dvd_mul_right ..))

/-- Admissibility is exactly the condition for solvability of the
three cyclic equations at every positive modulus with the same lattice. -/
theorem finite_iff (n : ℤ) :
    (∀ M : ℕ, M≠0 → Pass n 1 M) ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  refine ⟨fun h => Pass.necessary ?_,local_pass⟩
  rw [show (27:ℤ)^3*9=(((27^3*9:ℕ)):ℤ) by decide]
  exact h _ (by decide)

theorem universal (go : ∀ n : ℤ, (∀ M : ℕ, M≠0 → Pass n 1 M) → Pass n 1 0) :
    ∀ n : ℤ, SumOfThreeCubes.IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  intro n
  refine ⟨?_,fun h => (go n ((finite_iff n).mpr h)).exact⟩
  rintro ⟨x,y,z,rfl⟩
  have k : ∀ i j l : ZMod 9, i^3+j^3+l^3 ≠ 4 ∧ i^3+j^3+l^3 ≠ 5 := by decide +kernel
  rw [show (9:ℤ)=((9:ℕ):ℤ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 9,
    ←ZMod.intCast_eq_intCast_iff _ _ 9]
  simpa only [Int.cast_ofNat,Int.cast_add,Int.cast_pow,not_or] using k x y z

#print axioms local_pass
#print axioms finite_iff
#print axioms universal

end ThreeCubesResearch.CycleGrid
