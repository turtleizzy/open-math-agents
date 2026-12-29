import Dec29ICNSectionPair

/-! The functions may all depend on the output triple. No degree bound is imposed. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Polynomial

def sum (x y z : ℤ) := x^3+y^3+z^3

structure Gives (n a b c : ℚ) (x y z d : P) : Prop where
  identity : x^3+y^3+z^3=X*d^3
  finite : d.eval n≠0
  first : x.eval n=d.eval n*a
  second : y.eval n=d.eval n*b
  third : z.eval n=d.eval n*c

def Hit (a b c : ℤ) : Prop := ∃ x y z d : P, Gives (sum a b c) a b c x y z d

theorem primitive {n a b c : ℚ} {x y z d : P} (h : Gives n a b c x y z d) :
    ∃ q r s w : P, Gives n a b c q r s w ∧ Primitive q r s w := by
  induction k : d.natDegree using Nat.strong_induction_on generalizing x y z d with
  | h k ih =>
    by_cases hp : Primitive x y z d
    · exact ⟨x,y,z,d,h,hp⟩
    have bad : ¬(∀ p : P, Prime p → p ∣ d → p ∣ x → p ∣ y → p ∣ z → False) :=
      fun g => hp ⟨h.identity,g⟩
    push Not at bad
    obtain ⟨p,hp',⟨w,rfl⟩,⟨q,rfl⟩,⟨r,rfl⟩,⟨s,rfl⟩,_⟩ := bad
    obtain ⟨e,f,g,i,j⟩ := h
    rw [eval_mul] at f g i j
    rw [eval_mul] at g i j
    obtain ⟨pn,wn⟩ := mul_ne_zero_iff.mp f
    have w0 : w≠0 := fun u => wn (by simp [u])
    rw [natDegree_mul hp'.ne_zero w0] at k
    have lh := hp'.irreducible.natDegree_pos
    refine ih _ (show w.natDegree < _ by omega) (x:=q) (y:=r) (z:=s)
      (d:=w) ⟨?_,wn,?_,?_,?_⟩ rfl
    · apply mul_left_cancel₀ (pow_ne_zero 3 hp'.ne_zero)
      linear_combination e
    · exact mul_left_cancel₀ pn (by linear_combination g)
    · exact mul_left_cancel₀ pn (by linear_combination i)
    · exact mul_left_cancel₀ pn (by linear_combination j)

theorem Shares.cancel {n x y z : ℚ} (h : Shares n (z*x) (z*y)) (nz : z≠0) :
    Shares n x y := by
  obtain ⟨q,a,b,c,d,e,f,hx,hy⟩ := h
  refine ⟨q/z,a,b,c,d,e,f,?_,?_⟩
  · field_simp
    linear_combination hx
  · field_simp
    linear_combination hy

theorem hit_norm {a b c : ℤ} (h : Hit a b c) :
    Shares (sum a b c) (a+b:ℤ) (b+c:ℤ) ∨
    Shares (sum a b c) (b+c:ℤ) (c+a:ℤ) ∨
    Shares (sum a b c) (c+a:ℤ) (a+b:ℤ) := by
  obtain ⟨x,y,z,d,h⟩ := h
  obtain ⟨q,r,s,w,u,v⟩ := primitive h
  have e := v.specialization (sum a b c)
  rw [u.first,u.second,u.third] at e
  simp only [← mul_add] at e
  push_cast
  rcases e with i|i|i
  · exact .inl (i.cancel u.finite)
  · exact .inr (.inl (i.cancel u.finite))
  · exact .inr (.inr (i.cancel u.finite))

#print axioms primitive
#print axioms hit_norm
end ThreeCubesResearch.ICN.Section
