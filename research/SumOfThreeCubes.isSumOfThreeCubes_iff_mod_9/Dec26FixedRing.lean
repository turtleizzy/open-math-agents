import Dec26UnitSpan
import Dec26FixedCRT

/-! Move the unit-cube theorem to the subring of fixed algebraic integers.
The list form will be used as a sequence of steps in a quadratic identity. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R]

private theorem sum_neg (l : List R) : (l.map (fun x => -x)).sum= -l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,add_comm]

def sums (R : Type*) [CommRing R] : AddSubgroup R where
  carrier := {x | ∃ l : List R, (∀ a ∈ l, ∃ u : R, IsUnit u ∧ u^3=a) ∧ l.sum=x}
  zero_mem' := ⟨[],by simp⟩
  add_mem' := by
    rintro _ _ ⟨l,hl,rfl⟩ ⟨m,hm,rfl⟩
    refine ⟨l++m,?_,List.sum_append⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hl a) (hm a)
  neg_mem' := by
    rintro _ ⟨l,hl,rfl⟩
    refine ⟨l.map (fun x => -x),?_,sum_neg l⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨u,hu,rfl⟩ := hl a ha
    exact ⟨-u,hu.neg,by ring⟩

theorem single {u : R} (hu : IsUnit u) : u^3 ∈ sums R :=
  ⟨[u^3],fun a ha => ⟨u,hu,(List.mem_singleton.mp ha).symm⟩,by simp⟩

theorem integers (t : ℤ) : (t:R) ∈ sums R := by
  have ho : (1:R) ∈ sums R := by simpa using single (isUnit_one (M:=R))
  simpa [zsmul_eq_mul] using (sums R).zsmul_mem ho t

variable {K : Type*} [Field K]

def fixed (σ : K ≃+* K) : Subring K where
  carrier := {x | IsIntegral ℤ x ∧ σ x=x}
  zero_mem' := ⟨isIntegral_zero,map_zero σ⟩
  one_mem' := ⟨isIntegral_one,map_one σ⟩
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨hx.add hy,by rw [map_add,ex,ey]⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨hx.mul hy,by rw [map_mul,ex,ey]⟩
  neg_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨hx.neg,by rw [map_neg,ex]⟩

theorem integral {σ : K ≃+* K} (x : fixed σ) : IsIntegral ℤ (x:K) := x.property.1
theorem invariant {σ : K ≃+* K} (x : fixed σ) : σ (x:K)=(x:K) := x.property.2

variable [CharZero K] [IsAlgClosed K]

theorem span_multiple (σ : K ≃+* K) (x : fixed σ) : 2304*x ∈ sums (fixed σ) := by
  have inc : UnitCubes.span σ ≤
      (sums (fixed σ)).map (fixed σ).subtype.toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,b,ia,ib,ha,hb,hu,rfl⟩
    let A : fixed σ := ⟨a,ia,ha⟩
    let B : fixed σ := ⟨b,ib,hb⟩
    have hA : IsUnit A := isUnit_iff_dvd_one.mpr ⟨B,Subtype.ext hu.symm⟩
    exact AddSubgroup.mem_map.mpr ⟨A^3,single hA,rfl⟩
  obtain ⟨y,hy,ey⟩ := AddSubgroup.mem_map.mp
    (inc (UnitCubes.unit_span σ (invariant x) (integral x)))
  have he : y=2304*x := by
    apply Subtype.ext
    change (y:K) = _ at ey
    change (y:K) = (fixed σ).subtype (2304*x)
    rw [map_mul,map_ofNat]
    exact ey
  exact he ▸ hy

end ThreeCubesResearch.Fixed
