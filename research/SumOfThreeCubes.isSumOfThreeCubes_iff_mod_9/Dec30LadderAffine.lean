import Dec30LadderHeight

/-! One fixed rational linear expression survives at every band of primitive inputs. -/
namespace ThreeCubesResearch.Ladder

open Polynomial

variable {P Q : ℚ[X]}

theorem affine (n : Q≠0) (p : P.natDegree≤1) (q : Q.natDegree=0) :
    ∃ L A B : ℤ, 0< L ∧ ∀ d : Sample, d.x≠0 → Fits P Q d →
      L*d.k=d.g*(A*d.x+B*d.y) := by
  have nz : Q.coeff 0≠0 := by
    intro h
    apply n
    rw [eq_C_of_natDegree_eq_zero q,h,map_zero]
  let a := -(P.coeff 0)/Q.coeff 0
  let b := -(P.coeff 1)/Q.coeff 0
  have ra : (a.den:ℚ)*a=a.num := by rw [←Rat.num_div_den a];simp
  have rb : (b.den:ℚ)*b=b.num := by rw [←Rat.num_div_den b];simp
  refine ⟨a.den*(b.den:ℤ),a.num*b.den,b.num*a.den,
    by have := a.den_pos;have := b.den_pos;positivity,fun d u h => ?_⟩
  have dx : (d.x:ℚ)≠0 := by exact_mod_cast u
  have e : (d.k:ℚ)=d.g*(a*d.x+b*d.y) := by
    rw [Fits,eq_X_add_C_of_natDegree_le_one p,eq_C_of_natDegree_eq_zero q,
      eval_add,eval_mul,eval_C,eval_X,eval_C,eval_C,dir] at h
    unfold a b
    field_simp at h ⊢
    linear_combination h
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←ra,←rb,e]
  ring

theorem common_affine {t : ℕ} (f : ℕ → Slots t → Sample) (a : ∀ h, Distinct (f h))
    (b : ∀ h, Overlap t (f h) (f (h+1))) (c : ∀ h i, IsCoprime (f h i).x (f h i).y)
    (k : ∀ K : ℤ, 0≤ K → ∃ h, ∀ i, K*sizeOut (f h i)< height (f h i)^2) :
    ∃ L A B : ℤ, 0< L ∧ ∀ h, ∃ i, L*(f h i).k=(f h i).g*(A*(f h i).x+B*(f h i).y) := by
  obtain ⟨P,Q,r,n,s⟩ := chain f a b
  obtain ⟨p,q⟩ := low_degree r (by
    intro K w
    obtain ⟨h,u⟩ := k K w
    obtain ⟨i,l⟩ := s h
    exact ⟨f h i,(a h).nx _,(a h).gs _,c _ _,l,u i⟩)
  obtain ⟨L,U,V,l,d⟩ := affine n p q
  refine ⟨L,U,V,l,fun h => ?_⟩
  obtain ⟨i,z⟩ := s h
  exact ⟨i,d _ ((a h).nx _) z⟩

#print axioms common_affine

end ThreeCubesResearch.Ladder
