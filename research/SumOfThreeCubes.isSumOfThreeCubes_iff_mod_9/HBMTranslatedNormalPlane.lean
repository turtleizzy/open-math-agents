import HBMTranslatedPlaneLattice
import HBMTranslatedTraceCross

/-! Number of points in the rational lattice plane belonging to a primitive
three-dimensional normal. The normal may be arbitrarily large compared to
the size of the coordinates. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedNormalPlane
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedTraceCross HBMTranslatedPlaneLattice
open scoped Matrix Classical

def mag (v : Vec) : ℕ := univ.sup (fun i => (v i).natAbs)

theorem entry_le_mag (v : Vec) (i : Fin 3) : (v i).natAbs≤ mag v := le_sup (f:=fun i => (v i).natAbs) (mem_univ i)
theorem mag_le {v : Vec} {T : ℕ} (h : ∀ i,(v i).natAbs≤T) : mag v≤T := Finset.sup_le (fun i _ => h i)
theorem attain (v : Vec) : ∃ j,(v j).natAbs=mag v := by
  obtain ⟨j,_,h⟩ := univ.exists_max_image (fun i => (v i).natAbs) univ_nonempty
  exact ⟨j,le_antisymm (entry_le_mag ..) (mag_le fun i => h i (mem_univ i))⟩

def project (j : Fin 3) : Vec→+P2 where
  toFun x := (x (j+1),x (j+2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_det (j : Fin 3) (x y : Vec) : det (project j x) (project j y)=(x ⨯₃ y) j := by
  fin_cases j <;> rfl

private theorem dot_rotate (r x : Vec) (j : Fin 3) : r ⬝ᵥ x=r j*x j+r (j+1)*x (j+1)+r (j+2)*x (j+2) := by
  rw [dotProduct,Fin.sum_univ_three]
  fin_cases j
  · rfl
  · change r 0*x 0+r 1*x 1+r 2*x 2=r 1*x 1+r 2*x 2+r 0*x 0;ring
  · change r 0*x 0+r 1*x 1+r 2*x 2=r 2*x 2+r 0*x 0+r 1*x 1;ring

def plane (r : Vec) : AddSubgroup Vec where
  carrier := {x | r ⬝ᵥ x=0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by change r ⬝ᵥ (a+b)=0; rw [dotProduct_add,show r ⬝ᵥ a=0 from ha,show r ⬝ᵥ b=0 from hb,zero_add]
  neg_mem' {a} ha := by change r ⬝ᵥ (-a)=0;rw [dotProduct_neg,show r ⬝ᵥ a=0 from ha,neg_zero]

/-- A complete plane section of radius W, or any subset containing two
independent points, has at most 18 W²/||r||∞ points. -/
theorem count (r : Vec) (prim : content r=1) (W : ℕ) (U : Finset Vec)
    (orth : ∀ x∈U,r ⬝ᵥ x=0) (height : ∀ x∈U,mag x≤W)
    (indep : ∃ x∈U,∃ y∈U,x ⨯₃ y≠0) : (U.card:ℝ)≤18*(W:ℝ)^2/mag r := by
  obtain ⟨j,peak⟩ := attain r
  let f := project j
  let R := mag r
  let L := (plane r).map f
  have pos : 0<R := by
    by_contra! neg
    have zero : r=0 := funext (fun i => by have h := entry_le_mag r i;change mag r≤0 at neg;change r i=0;omega)
    rw [zero,content] at prim;simp at prim
  have rn : r j≠0 := Int.natAbs_pos.1 (peak ▸ pos)
  have modulus (s) (hs : s∈L) (x) (hx : x∈L) : (R:ℤ)∣det s x := by
    obtain ⟨s,hs,rfl⟩ := hs;obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨k,eq,_⟩ := primitive_normal r s x prim hs hx
    have ej := congrFun eq j
    change (s ⨯₃ x) j=k*r j at ej
    rw [show det (f s) (f x)=(s ⨯₃ x) j from proj_det ..,ej,←show (r j).natAbs=R from peak]
    rw [Int.natCast_natAbs,abs_dvd];exact dvd_mul_left _ _
  have inj : Set.InjOn f (U:Set Vec) := by
    intro x hx y hy same
    have aa := congrArg Prod.fst same;have bb := congrArg Prod.snd same
    change x (j+1)=y (j+1) at aa;change x (j+2)=y (j+2) at bb
    have dx := orth x hx;have dy := orth y hy
    rw [dot_rotate r x j,aa,bb] at dx
    rw [dot_rotate r y j] at dy
    have pivot : x j=y j := mul_left_cancel₀ rn (by linarith only [dx,dy])
    funext i
    fin_cases j <;> fin_cases i <;> first | exact pivot | exact aa | exact bb
  have independence : ∃ x∈U.image f,∃ y∈U.image f,det x y≠0 := by
    obtain ⟨x,hx,y,hy,ne⟩ := indep
    obtain ⟨k,eq,_⟩ := primitive_normal r x y prim (orth x hx) (orth y hy)
    have kn : k≠0 := by rintro rfl;rw [eq,zero_smul] at ne;exact ne rfl
    refine ⟨f x,mem_image_of_mem f hx,f y,mem_image_of_mem f hy,?_⟩
    rw [show det (f x) (f y)=(x ⨯₃ y) j from proj_det ..,eq]
    exact mul_ne_zero kn rn
  have res := HBMTranslatedPlaneLattice.count L (U.image f) R W pos modulus (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.1 hx;exact ⟨y,orth y hy,rfl⟩)
    (fun p hp => by
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hp
      exact (max_le (entry_le_mag x _) (entry_le_mag x _)).trans (height x hx)) independence
  rwa [card_image_of_injOn inj] at res

#print axioms count
end ThreeCubesResearch.HBMTranslatedNormalPlane
