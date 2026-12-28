import Dec28XSTriRigid
import Dec28XSTriTwin

/-! The mod-nine condition suffices for every fixed surplus, with a uniform
starting depth. The same triple of rows working for growing surpluses
would give the exact signed statement. -/
namespace ThreeCubesResearch.XS.Tri

def Admissible (n : ℤ) : Prop :=
  ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])

theorem cubic_residue (x : ℤ) : ∃ a : ℤ, -1≤a ∧ a≤1 ∧ 9∣x^3-a := by
  have e : (3:ℤ)∣x ∨ 3∣x-1 ∨ 3∣x+1 := by omega
  rcases e with ⟨q,rfl⟩|⟨q,h⟩|⟨q,h⟩
  · exact ⟨0,by decide,by decide,3*q^3,by ring⟩
  · rw [show x=3*q+1 by omega]
    exact ⟨1,by decide,by decide,3*q^3+3*q^2+q,by ring⟩
  · rw [show x=3*q-1 by omega]
    exact ⟨-1,by decide,by decide,3*q^3-3*q^2+q,by ring⟩

theorem admissible_of_level {n x y z : ℤ} (d : 9∣x^3+y^3+z^3-n) : Admissible n := by
  obtain ⟨a,p,q,u⟩ := cubic_residue x
  obtain ⟨b,s,t,v⟩ := cubic_residue y
  obtain ⟨c,e,f,w⟩ := cubic_residue z
  unfold Admissible Int.ModEq
  omega

theorem classes {n : ℤ} (h : Admissible n) :
    (∃ b c : ℤ, |b|≤1 ∧ (c=1 ∨ c= -1) ∧ 9∣n-b^3-c) ∨
    (∃ b : ℤ, (b=1 ∨ b= -1) ∧ 9∣n-3*b) := by
  unfold Admissible Int.ModEq at h
  have e : 9∣n ∨ 9∣n-1 ∨ 9∣n+1 ∨ 9∣n-2 ∨ 9∣n+2 ∨ 9∣n-3 ∨ 9∣n+3 := by omega
  rcases e with e|e|e|e|e|e|e
  · exact Or.inl ⟨1,-1,by decide,by decide,by norm_num; omega⟩
  · exact Or.inl ⟨0,1,by decide,by decide,by norm_num; omega⟩
  · exact Or.inl ⟨0,-1,by decide,by decide,by norm_num; omega⟩
  · exact Or.inl ⟨1,1,by decide,by decide,by norm_num; omega⟩
  · exact Or.inl ⟨-1,-1,by decide,by decide,by norm_num; omega⟩
  · exact Or.inr ⟨1,by decide,by omega⟩
  · exact Or.inr ⟨-1,by decide,by omega⟩

theorem fixed_surplus (n : ℤ) :
    Admissible n ↔ ∀ r : ℕ, 0<r → Strong n (2*r+2) (r+1) := by
  constructor
  · intro h r hr
    rcases classes h with ⟨b,c,hb,hc,root⟩|⟨b,hb,root⟩
    · exact (unit_tail hb hc root (k:=(r+1)/2) (by omega)).weaken (by omega) (by omega)
    · exact triple_unit hb root hr
  · intro h
    obtain ⟨x,y,z,t⟩ := h 1 (by decide)
    exact admissible_of_level ((pow_dvd_pow (3:ℤ) (by decide : 2≤4+(1+1))).trans
      (t 4 (by decide)))

theorem quantifier_reduction :
    (∀ n : ℤ, (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    (∀ n : ℤ, (∀ r : ℕ, 0<r → Strong n (2*r+2) (r+1)) → ∃ x y z : Ternary, Accurate x y z n) := by
  constructor
  · exact fun h n s => (exact_iff_ternary n).mp ((h n).mpr ((fixed_surplus n).mpr s))
  · intro h n
    constructor
    · rintro ⟨a,b,c,e⟩
      exact admissible_of_level (x:=a) (y:=b) (z:=c) (by rw [←e,sub_self]; exact dvd_zero _)
    · exact fun a => (exact_iff_ternary n).mpr (h n ((fixed_surplus n).mp a))

#print axioms fixed_surplus
#print axioms quantifier_reduction
end ThreeCubesResearch.XS.Tri
