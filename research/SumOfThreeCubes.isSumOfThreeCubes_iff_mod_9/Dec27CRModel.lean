import Dec27CRLayer

/-! If the level has valuation prime to three, a cubic sum of Laurent
sextics forces a one-sided boundary tangent or coincidence. This theorem
only needs explicit factorizations of the coefficients in a domain
and their reductions to a field. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial

variable {K R : Type*} [CommRing R] [IsDomain R] [Field K]
  {s : Finset ℕ} {e : ℕ} {b : ℕ → ℕ}
  {π r : R} {ρ : R →+* K} {v : ℕ → V R}

structure Model (ρ : R →+* K) (s : Finset ℕ) (π r : R) (e : ℕ)
    (b : ℕ → ℕ) (v : ℕ → V R) : Prop where
  left : 0 ∈ s
  right : 6 ∈ s
  bound : ∀ i ∈ s, i ≤ 6
  ram : ¬ (3:ℤ) ∣ (e:ℤ)
  ne : π ≠ 0
  van : ρ π=0
  unit : ρ r ≠ 0
  prim : ∀ i ∈ s, residue ρ v i ≠ 0
  eq : form (table s (scaled π b v)) = C (π^e*r)*X^9

theorem Model.grade (m : Model ρ s π r e b v) :
    Graded s (offset b e) (e:ℤ) (residue ρ v) (ρ r) := by
  refine ⟨⟨m.left,m.right,m.bound,m.ram,?_⟩,m.unit,m.prim,?_⟩
  · intro i _
    exact ⟨b i,by unfold offset;ring⟩
  intro p q hq j _ lo
  exact layer m.ne m.van m.unit m.eq hq lo

theorem Model.collapse (m : Model ρ s π r e b v) (ch : (3:K) ≠ 0)
    (h : Ray (residue ρ v 6) (reflect (residue ρ v 0))) :
    Ray (residue ρ v 0) (reflect (residue ρ v 0)) :=
  (m.grade.mirrored ch h).trans h

theorem Model.boundary (m : Model ρ s π r e b v) : form (residue ρ v 0)=0 := by
  have ec := congrArg (constantCoeff (R:=R)) m.eq
  have lm := m.left
  have ex : constantCoeff (X:R[X])=0 := by simp
  have c : (π^(b 0))^3 * form (v 0)=0 := by
    have ck (i : Fin 3) : constantCoeff (table s (scaled π b v) i) = π^(b 0)*v 0 i := by
      unfold table
      rw [map_sum,Finset.sum_eq_single_of_mem 0 lm]
      · rw [pow_zero,mul_one]
        exact coeff_C_zero
      intro j _ hj
      rw [map_mul,map_pow,ex,zero_pow hj,mul_zero]
    unfold form at ec
    rw [map_add,map_add,map_pow,map_pow,map_pow,ck,ck,ck,map_mul,map_pow,
      ex,zero_pow (by decide : 9≠0),mul_zero] at ec
    unfold form
    linear_combination ec
  have h := (mul_eq_zero.mp c).resolve_left (pow_ne_zero _ (pow_ne_zero _ m.ne))
  simpa [form,residue] using congrArg ρ h

theorem mirror_slope (a : V K) (h : Ray a (reflect a)) (ha : form a=0)
    (t : K) (ht : a 2 = t*(a 0+a 1)) :
    a 0+a 1=0 ∨ 1+4*t^3=0 := by
  by_cases e : a 0+a 1=0
  · exact Or.inl e
  obtain ⟨c,_,b⟩ := h
  have b₀ : a 0 = c*(a 1) := b 0
  have b₁ : a 1 = c*(a 0) := b 1
  have hc : c=1 := by
    apply mul_right_cancel₀ e
    linear_combination -b₀ - b₁
  rw [hc,one_mul] at b₀
  unfold form at ha
  rw [ht] at ha
  right
  apply (mul_eq_zero.mp (show (a 0+a 1)^3*(1+4*t^3)=0 by
    linear_combination 4*ha - 3*(a 0+a 1)*(a 0-a 1)*b₀)).resolve_left (pow_ne_zero 3 e)

theorem Model.slope (m : Model ρ s π r e b v) (ch : (3:K) ≠ 0)
    (h : Ray (residue ρ v 6) (reflect (residue ρ v 0))) (t : K)
    (ht : residue ρ v 0 2=t*(residue ρ v 0 0+residue ρ v 0 1)) :
    residue ρ v 0 0+residue ρ v 0 1=0 ∨ 1+4*t^3=0 :=
  mirror_slope _ (m.collapse ch h) m.boundary t ht

#print axioms Model.slope
end ThreeCubesResearch.CubicReturn
