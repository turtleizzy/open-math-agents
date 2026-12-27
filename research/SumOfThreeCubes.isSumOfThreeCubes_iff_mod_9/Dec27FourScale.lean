import Dec27FourThree

/-! Explicit parameters for the line. An auxiliary difference of cubes
controls the primes dividing the multiplier as well as the residue at 7. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine

def aux (n : ℤ) := 3*(n+2)
def scale (n j : ℤ) := (1+21*aux n*n*j)^3-aux n^3*n
def dir (n j : ℤ) := n*scale n j^3

variable {n j v : ℤ}

theorem scale_nine (n j : ℤ) : (scale n j:ZMod 9)=1 := by
  unfold scale aux
  push_cast
  rw [show (21:ZMod 9)=3 by decide,show (3:ZMod 9)*(3*(n+2))=0 by
    rw [←mul_assoc,show (3:ZMod 9)*3=0 by decide,zero_mul]]
  rw [mul_pow,show (3:ZMod 9)^3=0 by decide]
  simp

theorem dir_nine (n j : ℤ) : (dir n j:ZMod 9)=n := by
  simp [dir,scale_nine]

theorem mate (hn : (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2) (j : ℤ) :
    ∃ v : ℤ, 3*v=1+dir n j := by
  have e : (1+dir n j:ℤ)≡0 [ZMOD 9] ∨ (1+dir n j:ℤ)≡3 [ZMOD 9] := by
    rcases hn with h|h
    · left
      exact (ZMod.intCast_eq_intCast_iff _ _ 9).mp (by push_cast;rw [dir_nine,h];decide)
    · right
      exact (ZMod.intCast_eq_intCast_iff _ _ 9).mp (by push_cast;rw [dir_nine,h];decide)
  have d : (3:ℤ)∣1+dir n j := by unfold Int.ModEq at e;omega
  obtain ⟨v,h⟩ := d
  exact ⟨v,h.symm⟩

variable {p : ℕ} [Fact p.Prime]

theorem scale_one (hn : (n:ZMod p)=0) (j : ℤ) : (scale n j:ZMod p)=1 := by
  unfold scale
  push_cast
  simp [hn]

theorem scale_zero (hs : (scale n j:ZMod p)=0) : ∃ a : ZMod p, a^3=n := by
  unfold scale at hs
  push_cast at hs
  have ha : (aux n:ZMod p)≠0 := by intro e;simp [e] at hs
  refine ⟨(1+21*(aux n:ZMod p)*n*j)/aux n,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 3 ha)]
  linear_combination hs

theorem dir_seven (n j : ℤ) : (dir n j:ZMod 7)=
    (n:ZMod 7)*(1-(3*(n+2))^3*n)^3 := by
  unfold dir scale aux
  push_cast
  rw [show (21:ZMod 7)=0 by decide]
  simp

theorem primitive (h : 3*v=1+dir n j) : IsCoprime (dir n j) v :=
  ⟨-1,3,by linear_combination h⟩

end ThreeCubesResearch.RaySufficiency.HesseLine
