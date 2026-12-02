import ProjectivePrimeDirections
import RamifiedPrimeLocalCharts

/-! Binary direction charts with bounded coordinate-pair gcd, and local
choices that allow all three coordinates to be pairwise coprime. -/
namespace ThreeCubesResearch.PairwisePrimeDirectionCharts
open CubeDescentFamily RichmondPrimeSquareCriterion

def avoids_axes {K : Type*} [Zero K] (x y z : K) :=
  (x≠0 ∨ y≠0) ∧ (x≠0 ∨ z≠0) ∧ (y≠0 ∨ z≠0)

private theorem missing {K : Type*} [Field K] (b c : K) (two : (2:K)≠0) (nz : b≠0 ∨ c≠0) :
    ∃u v w : K, b^2*v+c^2*w=0 ∧ u^3+v^3+w^3≠0 ∧ avoids_axes u v w := by
  have last : c^2≠0 ∨ -b^2≠0 := nz.elim (fun h => Or.inr (neg_ne_zero.mpr (pow_ne_zero _ h)))
    (fun h => Or.inl (pow_ne_zero _ h))
  have use (u : K) (un : u≠0) (f : u^3+(c^2)^3+(-b^2)^3≠0) :
      ∃u v w : K,b^2*v+c^2*w=0 ∧ u^3+v^3+w^3≠0 ∧ avoids_axes u v w :=
    ⟨u,c^2,-b^2,by ring,f,Or.inl un,Or.inl un,last⟩
  by_cases z : (1:K)^3+(c^2)^3+(-b^2)^3=0
  · apply use (-1) (neg_ne_zero.mpr one_ne_zero)
    intro v
    apply two
    linear_combination z-v
  · exact use 1 one_ne_zero z

theorem tangent {K : Type*} [Field K] (a b c : K) (six : (6:K)≠0)
    (nonzero : a≠0 ∨ b≠0 ∨ c≠0) :
    ∃u v w : K,a^2*u+b^2*v+c^2*w=0 ∧ u^3+v^3+w^3≠0 ∧ avoids_axes u v w := by
  have two : (2:K)≠0 := fun z => six (by linear_combination 3*z)
  by_cases ha : a=0
  · subst a
    simpa using missing b c two (by simpa using nonzero)
  by_cases hb : b=0
  · subst b
    obtain ⟨v,u,w,l,f,avo⟩ := missing a c two (Or.inl ha)
    exact ⟨u,v,w,by simpa using l,by simpa [add_comm] using f,by unfold avoids_axes at *;tauto⟩
  by_cases hc : c=0
  · subst c
    obtain ⟨w,u,v,l,f,avo⟩ := missing a b two (Or.inl ha)
    exact ⟨u,v,w,by simpa using l,by simpa [add_comm,add_left_comm,add_assoc] using f,
      by unfold avoids_axes at *;tauto⟩
  obtain ⟨u,v,w,l,f⟩ := RamifiedPrimeLocalCharts.tangent_unit a b c six nonzero
  refine ⟨u,v,w,l,f,?_,?_,?_⟩
  · by_contra! h
    rw [h.1,h.2] at l f
    simp_all
  · by_contra! h
    rw [h.1,h.2] at l f
    simp_all
  · by_contra! h
    rw [h.1,h.2] at l f
    simp_all

theorem pair_minor {a b c f h u v k : ℤ} (cop : IsCoprime u v)
    (one : k∣a*u+h*b*v) (two : k∣c*u+h*f*v) : k∣h*(a*f-b*c) := by
  obtain ⟨i,j,bez⟩ := cop
  obtain ⟨s,hs⟩ := one
  obtain ⟨t,ht⟩ := two
  refine ⟨h*i*(f*s-b*t)+j*(a*t-c*s),?_⟩
  linear_combination (-h*(a*f-b*c))*bez+(h*i*f-j*c)*hs+(j*a-h*i*b)*ht

theorem odd_source (n : ZMod 4) (hn : n=1 ∨ n=3) :
    let D := 9*n^2-3*n+1
    let d := 3*D
    let a := (3*n+1)*D
    let b := 9*n-a
    let c := 9*n*(1-3*n)
    let u := a-d
    let v := b-d*n
    let w := c-3*d
    1^3+n^3+(3:ZMod 4)^3=n ∧
    d*(a+n^2*b+9*c)-(a^2+n*b^2+3*c^2)=2 ∧
    (u=1 ∨ u=3) ∧ (v=0 ∨ v=2) ∧ (w=1 ∨ w=3) := by
  rcases hn with rfl | rfl <;> decide +kernel

#print axioms tangent
#print axioms pair_minor
#print axioms odd_source
end ThreeCubesResearch.PairwisePrimeDirectionCharts
