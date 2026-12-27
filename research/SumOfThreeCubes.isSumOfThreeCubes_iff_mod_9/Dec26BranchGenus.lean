import Dec26FlexCore

/-! A fixed genus-two curve constrains the quadratic base changes. -/
namespace ThreeCubesResearch.Branch

def Relations (M x y u v : ℚ) : Prop :=
  (x+u)^2 = x^2+2*M*y ∧ (y+v)^2 = y^2+2*x ∧
  (x+u)^3+M*(y+v)^3 = x^3+M*(y^3+6*x*y)+M^2

def locus : Set (ℚ × ℚ) :=
  {t | t.2^2=(1-t.1)*(t.1^4-16*t.1^3-12*t.1^2-4*t.1+4)}

def level (t : ℚ × ℚ) : ℚ :=
  (4-t.1)/(2-2*t.1-3*t.1^2-t.2)

variable {M x y u v p U V : ℚ}

theorem eliminate (h : Relations M x y u v) :
    (4*M-u*v)*(u^3+M*v^3)=4*M^3-4*M^2*u*v-6*M*u^2*v^2 := by
  obtain ⟨a,b,c⟩ := h
  linear_combination 4*(M-u*v)*c +
    (3*(u^2*v+M*v^2)-6*(M-u*v)*x)*a +
    (3*M*(u^2+u*v^2)-6*M*(M-u*v)*y)*b

theorem normalize (hM : M≠0) (h : Relations M x y u v) :
    let P := u*v/M
    let A := u^3/M^2
    let B := v^3/M
    A*B=P^3 ∧ (4-P)*(A+B)=4-4*P-6*P^2 := by
  dsimp
  constructor
  · field_simp
  · field_simp
    linear_combination eliminate h

theorem genus (hprod : U*V=p^3) (hsum : (4-p)*(U+V)=4-4*p-6*p^2) :
    (p,(4-p)*(U-V)/2) ∈ locus := by
  change ((4-p)*(U-V)/2)^2=(1-p)*(p^4-16*p^3-12*p^2-4*p+4)
  linear_combination ((4-p)*(U+V)+4-4*p-6*p^2)*hsum/4 - (4-p)^2*hprod

theorem tag (hsum : (4-p)*(U+V)=4-4*p-6*p^2) (hv : V≠0) :
    level (p,(4-p)*(U-V)/2)=1/V := by
  have hp : 4-p≠0 := by
    intro e
    rw [show p=4 by linarith] at hsum
    norm_num at hsum
  have e : 2-2*p-3*p^2-(4-p)*(U-V)/2=(4-p)*V := by
    linear_combination -hsum/2
  change (4-p)/(2-2*p-3*p^2-(4-p)*(U-V)/2)=1/V
  rw [e]
  field_simp

theorem class_of_relations (hM : M≠0) (h : Relations M x y u v) :
    ∃ c ∈ insert 1 (level '' locus), ∃ r : ℚ, M = c*r^3 := by
  obtain ⟨hp,hs⟩ := normalize hM h
  by_cases hv : v=0
  · rw [hv] at hs
    have hu : u^3=M^2 := by
      have hh : u^3/M^2=1 := by
        simp only [mul_zero,zero_div,zero_pow (by decide : 3≠0),add_zero] at hs
        linarith
      exact (div_eq_iff (pow_ne_zero _ hM)).mp hh |>.trans (one_mul _)
    refine ⟨1,Set.mem_insert _ _,u^2/M,?_⟩
    field_simp
    linear_combination -(M^2+u^3)*hu
  · let t : ℚ × ℚ := (u*v/M,(4-u*v/M)*(u^3/M^2-v^3/M)/2)
    refine ⟨level t,Set.mem_insert_of_mem _ ⟨t,genus hp hs,rfl⟩,v,?_⟩
    have e : level t = 1/(v^3/M) := tag hs (div_ne_zero (pow_ne_zero _ hv) hM)
    rw [e]
    field_simp

/-- The implication is formal. The input finiteness theorem is used on paper only. -/
theorem finite_classes (h : locus.Finite) :
    ∃ S : Set ℚ, S.Finite ∧ ∀ M x y u v : ℚ, M≠0 → Relations M x y u v →
      ∃ c ∈ S, ∃ r : ℚ, M=c*r^3 :=
  ⟨insert 1 (level '' locus),(h.image level).insert 1,
    fun _ _ _ _ _ hM he => class_of_relations hM he⟩

#print axioms eliminate
#print axioms genus
#print axioms class_of_relations
#print axioms finite_classes

end ThreeCubesResearch.Branch
