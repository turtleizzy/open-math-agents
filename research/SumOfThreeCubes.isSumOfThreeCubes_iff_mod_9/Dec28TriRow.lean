import Dec28TriExact
import Dec28TriSort

/-! Exact signed criterion with dyadic precision determined by a ratio of coordinates. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress SumOfThreeCubes

variable {n m x y z d : ℤ}

def Precision (x y : ℤ) (k : ℕ) : Prop :=
  86*x^2≤2^k*y^2 ∧ 2^k*y^2<172*x^2

theorem precise (hy : y≠0) (hx : |y|≤|x|) : ∃ k : ℕ, Precision x y k := by
  have yh := sq_pos_of_ne_zero hy
  have e := pow_le_pow_left₀ (abs_nonneg y) hx 2
  rw [sq_abs,sq_abs] at e
  have hs : ∃ j : ℕ, 86*x^2≤2^j*y^2 := by
    let r := (86*x^2).toNat
    have t : (r:ℤ)<(2:ℤ)^r := by exact_mod_cast Nat.lt_two_pow_self (n:=r)
    have l : 86*x^2≤(r:ℤ) := by unfold r;omega
    exact ⟨r, (l.trans t.le).trans (le_mul_of_one_le_right (by positivity) (by omega : 1≤y^2))⟩
  let k := Nat.find hs
  have u : 86*x^2≤2^k*y^2 := Nat.find_spec hs
  refine ⟨k,u,?_⟩
  have hk : k≠0 := by intro z;rw [z,pow_zero,one_mul] at u;omega
  have v : 2^(k-1)*y^2<86*x^2 := lt_of_not_ge (Nat.find_min hs (by omega : k-1<k))
  rw [show (2:ℤ)^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  linarith

def Row (n : ℤ) : Prop := ∃ (d m x y z : ℤ) (k : ℕ), 0<d ∧ n=d^3*m ∧
  Primitive x y z ∧ Range m x y z ∧ Precision x y k ∧
  x^3+y^3+z^3 ≡ m [ZMOD 2^k] ∧ Tests m x y z

theorem Row.sound (h : Row n) : IsSumOfThreeCubes n := by
  obtain ⟨d,m,x,y,z,k,_,hd,g,r,v,e,t⟩ := h
  have s := t.exact (k:=k) g r e.symm.dvd v.1
  exact ⟨d*x,d*y,d*z,by rw [hd,s];ring⟩

theorem row_iff (h : ¬∃ t : ℤ, t^3=n) : Row n ↔ IsSumOfThreeCubes n := by
  refine ⟨Row.sound,fun a => ?_⟩
  obtain ⟨d,x,y,z,hd,e,hy,hx,g⟩ := strip (fun u => h ⟨0,by simp [u]⟩) a
  have u : y≠0 := by
    rintro rfl
    have v : z=0 := abs_eq_zero.mp (le_antisymm (by simpa only [abs_zero] using hy) (abs_nonneg z))
    exact h ⟨d*x,by rw [e,v];ring⟩
  obtain ⟨k,s⟩ := precise u hx
  refine ⟨d,_,x,y,z,k,hd,e,g,Range.of_eq rfl hy hx,s,Int.ModEq.refl _,Tests.iff_error.mpr ?_⟩
  simp [R]

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → Row n := by
  refine ⟨fun h n ha u => (row_iff u).mpr ((h n).mpr ha),fun h n =>
    ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩⟩
  by_cases u : ∃ a : ℤ, a^3=n
  · obtain ⟨a,rfl⟩ := u
    exact ⟨a,0,0,by simp⟩
  exact (h n ha u).sound

#print axioms row_iff
#print axioms criterion

end ThreeCubesResearch.ThreeNorms
