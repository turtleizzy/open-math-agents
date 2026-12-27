import Dec26BranchMod

/-! Finiteness on the fixed curve implies finiteness of the cube classes
of all the nonzero levels passing this polynomial test. -/
namespace ThreeCubesResearch.Branch
open Polynomial

/-- A square minus a cube, of degree at most five, divisible by the branch quartic.
The constant and leading terms are already written as cubes and squares. -/
def Short (M : ℚ) : Prop :=
  ∃ a b c p q : ℚ,
    quad (a^2) c (b^2) ≠ 0 ∧
    cubic a p q b ^ 2 ≠ quad (a^2) c (b^2) ^ 3 ∧
    X^3-C M ∣ cubic a p q b ^ 2 - quad (a^2) c (b^2) ^ 3

variable {M a b x y : ℚ}

private theorem aligned (hn : ∀ t : ℚ, t^3≠M)
    (ha : a^2=x^2) (hb : b^2=y^2)
    (e : a^3+M*b^3=x^3+M*y^3) : a^3=x^3 ∧ b^3=y^3 := by
  have hM : M≠0 := fun h => hn 0 (by rw [h]; norm_num)
  by_cases he : b^3=y^3
  · rw [he] at e
    exact ⟨by linarith,he⟩
  have hax : a^3≠x^3 := by
    intro h
    apply he
    exact mul_left_cancel₀ hM (by linear_combination e-h)
  have h1 : a= -x := (sq_eq_sq_iff_eq_or_eq_neg.mp ha).resolve_left
    (fun h => hax (by rw [h]))
  have h2 : b= -y := (sq_eq_sq_iff_eq_or_eq_neg.mp hb).resolve_left
    (fun h => he (by rw [h]))
  have hy : y≠0 := by
    intro h
    exact he (by rw [h2,h]; norm_num)
  rw [h1,h2] at e
  exfalso
  apply hn (-x/y)
  rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
  linear_combination e/2

theorem short_relations (hn : ∀ t : ℚ, t^3≠M) (hs : Short M) :
    ∃ x y u v : ℚ, Relations M x y u v := by
  obtain ⟨a,b,c,p,q,hb,hne,h⟩ := hs
  obtain ⟨x,y,z,ea,ec,eb,ed,ep,eq⟩ := split_branch hn hb h
  have hz : z≠0 := by
    intro hz
    rw [hz] at ea ec eb ed ep eq
    simp only [mul_zero,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),
        zero_add,add_zero] at ea ec eb ed ep eq
    obtain ⟨ha,hb'⟩ := aligned hn ea eb ed
    apply hne
    unfold cubic quad
    rw [ea,ec,eb,ep,eq,ha,hb']
    simp only [map_pow,map_mul,map_ofNat]
    ring
  refine ⟨x/z,y/z,(a-x)/z,(b-y)/z,?_⟩
  unfold Relations
  rw [←add_div,←add_div,add_sub_cancel,add_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination ea
  · field_simp
    linear_combination eb
  · field_simp
    linear_combination ed

/-- No claim that the indicated genus-two finiteness result is formalized. -/
theorem short_finite_classes (h : locus.Finite) :
    ∃ S : Set ℚ, S.Finite ∧ ∀ M : ℚ, M≠0 → Short M →
      ∃ c ∈ S, ∃ r : ℚ, M=c*r^3 := by
  obtain ⟨S,hs,he⟩ := finite_classes h
  refine ⟨insert 1 S,hs.insert 1,?_⟩
  intro M hM hm
  by_cases hn : ∃ t : ℚ, t^3=M
  · obtain ⟨t,ht⟩ := hn
    exact ⟨1,Set.mem_insert _ _,t,by rw [ht,one_mul]⟩
  have hn' : ∀ t : ℚ, t^3≠M := not_exists.mp hn
  obtain ⟨x,y,u,v,hu⟩ := short_relations hn' hm
  obtain ⟨c,hc,w⟩ := he M x y u v hM hu
  exact ⟨c,Set.mem_insert_of_mem _ hc,w⟩

#print axioms short_relations
#print axioms short_finite_classes

end ThreeCubesResearch.Branch
