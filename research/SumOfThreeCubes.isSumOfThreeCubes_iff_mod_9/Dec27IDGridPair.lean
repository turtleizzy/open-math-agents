import Dec27IDGridHeight

/-! At every nonzero signed level, the first two coordinates can carry a
large cube divisor before choosing the third coordinate. -/
namespace ThreeCubesResearch.CubeFactor.Grid.Pair

variable {n x y d r : ℤ} {p : ℕ}

structure Row (n x y d r : ℤ) (p : ℕ) : Prop where
  identity : n=x^3+y^3+d^3*r
  cop : IsCoprime d (42*n)
  first : |x|^207≤constant n*d^238
  second : |y|^207≤constant n*d^238
  residue : (r:ZMod p)=(n:ZMod p)
  unit : (d:ZMod p)=1
  positive : 0<d
  opposite : n*x<0 ∧ n*y<0

theorem rows (hn : n≠0) (hp : p.Prime) (hp₀ : 126<p) (H : ℕ) :
    ∃ x y d r : ℤ, (H:ℤ)<d ∧ Row n x y d r p := by
  obtain ⟨T,D,R,hD,h⟩ := input hn hp hp₀ H
  obtain ⟨d,he,hd,hc,hp',ht⟩ := h.outer
  have hD' := h.positive
  have h₁ : 0<3+5*d := by omega
  have h₂ : 0<6+d := by omega
  refine ⟨T*(3+5*d),T*(6+d),d*D,R,
    hD.trans_le (le_mul_of_one_le_left hD'.le hd),?_,hc.mul_left h.cop,
    h.height hd ht _ h₁.le (by omega), h.height hd ht _ h₂.le (by omega),
    h.residue,?_,by positivity,?_,?_⟩
  · have hf := quartic he
    linear_combination hf + d^3*h.identity
  · simp [hp',h.inner]
  · rw [←mul_assoc]
    exact mul_neg_of_neg_of_pos h.opposite h₁
  · rw [←mul_assoc]
    exact mul_neg_of_neg_of_pos h.opposite h₂

theorem paired (hn : n≠0) (H : ℕ) :
    ∃ x y d r : ℤ, (H:ℤ)<d ∧ n=x^3+y^3+d^3*r ∧ IsCoprime d (42*n) ∧
      |x|^207≤constant n*d^238 ∧ |y|^207≤constant n*d^238 ∧ n*x<0 ∧ n*y<0 := by
  obtain ⟨x,y,d,r,hd,h⟩ := rows hn (p:=127) (by decide) (by decide) H
  exact ⟨x,y,d,r,hd,h.identity,h.cop,h.first,h.second,h.opposite⟩

#print axioms rows
#print axioms paired

end ThreeCubesResearch.CubeFactor.Grid.Pair
