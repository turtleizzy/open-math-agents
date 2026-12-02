import HBMTranslatedHeckeClassFilter

/-! The unit correction in the construction of ideal characters. Full
real coordinates in the basis of Dirichlet units are applied before
reducing the weighted sum of logarithms modulo 1. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeUnitTwist
open Finset NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  NumberField.mixedEmbedding
open scoped Classical
abbrev Phase := Multiplicative (AddCircle (1:ℝ))
variable (K : Type*) [Field K] [NumberField K]

def unitMap : (𝓞 K)ˣ→*Kˣ := _root_.Units.map (algebraMap (𝓞 K) K).toMonoidHom

def coord (x : Kˣ) (i : Fin (rank K)) : ℝ :=
  ((basisUnitLattice K).ofZLatticeBasis ℝ _).repr (logMap (mixedEmbedding K (x:K))) i

theorem coord_mul (x y : Kˣ) (i : Fin (rank K)) :
    coord K (x*y) i=coord K x i+coord K y i := by
  unfold coord
  rw [_root_.Units.val_mul,map_mul,logMap_mul,map_add];rfl
  all_goals simp [norm_eq_norm,Rat.cast_abs,Algebra.norm_eq_zero_iff]

theorem coord_fund (i j : Fin (rank K)) :
    coord K (unitMap K (fundSystem K i)) j=if i=j then 1 else 0 := by
  change ((basisUnitLattice K).ofZLatticeBasis ℝ _).repr
    (logMap (mixedEmbedding K (fundSystem K i))) j=_
  rw [logMap_eq_logEmbedding,logEmbedding_fundSystem,Module.Basis.ofZLatticeBasis_repr_apply,
      Module.Basis.repr_self,Finsupp.single_apply];split <;> simp_all

theorem coord_torsion {u : (𝓞 K)ˣ} (hu : u∈torsion K) (i : Fin (rank K)) :
    coord K (unitMap K u) i=0 := by
  change ((basisUnitLattice K).ofZLatticeBasis ℝ _).repr (logMap (mixedEmbedding K u)) i=0
  rw [logMap_eq_logEmbedding,logEmbedding_eq_zero_iff.2 hu,map_zero];rfl

def arch (t : Fin (rank K)→ℝ) : Kˣ→*Phase where
  toFun x := Multiplicative.ofAdd ((↑(∑ i,t i*coord K x i):AddCircle (1:ℝ)))
  map_one' := by simp [coord]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (↑(∑ i,t i*coord K (x*y) i):AddCircle (1:ℝ))= (↑(∑ i,t i*coord K x i):AddCircle (1:ℝ))+(↑(∑ i,t i*coord K y i):AddCircle (1:ℝ))
    simp_rw [coord_mul,mul_add,sum_add_distrib,QuotientAddGroup.mk_add]

theorem fund (t : Fin (rank K)→ℝ) (i : Fin (rank K)) :
    arch K t (unitMap K (fundSystem K i))=Multiplicative.ofAdd (t i:AddCircle (1:ℝ)) := by
  dsimp only [arch,MonoidHom.coe_mk,OneHom.coe_mk]
  simp [coord_fund]

theorem kill_bounded (χ : Kˣ→*Phase) (χtors : ∀ u∈torsion K,χ (unitMap K u)=1) :
    ∃ t : Fin (rank K)→ℝ,(∀ i,0≤t i ∧ t i<1) ∧ ∀ u : (𝓞 K)ˣ,(χ/(arch K t)) (unitMap K u)=1 := by
  have lift (i : Fin (rank K)) : ∃ a : ℝ,(a:AddCircle (1:ℝ))=(χ (unitMap K (fundSystem K i))).toAdd :=
    QuotientAddGroup.mk_surjective _
  choose a ha using lift
  let t (i : Fin (rank K)) := Int.fract (a i)
  have ht (i : Fin (rank K)) : (t i:AddCircle (1:ℝ))=(χ (unitMap K (fundSystem K i))).toAdd := by
    dsimp only [t];rw [AddCircle.coe_fract,ha]
  refine ⟨t,fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  let ψ := (χ/(arch K t)).comp (unitMap K)
  have le : Subgroup.closure (Set.range (fundSystem K))⊔torsion K≤ψ.ker := by
    refine sup_le ((Subgroup.closure_le ψ.ker).2 ?_) ?_
    · rintro u ⟨i,rfl⟩
      change χ (unitMap K (fundSystem K i))/arch K t (unitMap K (fundSystem K i))=1
      rw [fund,div_eq_one];exact (congrArg Multiplicative.ofAdd (ht i)).symm
    · intro u hu
      change χ (unitMap K u)/arch K t (unitMap K u)=1
      simp [χtors u hu,arch,coord_torsion K hu]
  rw [closure_fundSystem_sup_torsion_eq_top] at le
  exact fun u => le (Subgroup.mem_top u)

theorem kill (χ : Kˣ→*Phase) (χtors : ∀ u∈torsion K,χ (unitMap K u)=1) :
    ∃ t : Fin (rank K)→ℝ,∀ u : (𝓞 K)ˣ,(χ/(arch K t)) (unitMap K u)=1 := by
  obtain ⟨t,_,h⟩ := kill_bounded K χ χtors
  exact ⟨t,h⟩

/-- A periodic correction of period one cannot change a nontrivial
phase on a positive fundamental unit. -/
theorem fractional_period {G : Type*} [Group G] (χ : G→*Phase) (u x : G)
    (ψ : G→ℝ) (step : ψ (u*x)=ψ x+1) (t : ℝ) (nontrivial : χ u≠1) :
    χ (u*x)*Multiplicative.ofAdd ((↑(-t*Int.fract (ψ (u*x))):AddCircle (1:ℝ))) ≠
      χ x*Multiplicative.ofAdd ((↑(-t*Int.fract (ψ x)):AddCircle (1:ℝ))) := by
  rw [step,Int.fract_add_one,map_mul]
  intro eq
  apply nontrivial;have h := mul_right_cancel eq; simpa using (mul_right_cancel (b:=χ x) (a:=χ u) (c:=1) (by simpa using h))

#print axioms coord_fund
#print axioms kill
#print axioms fractional_period
end ThreeCubesResearch.HBMTranslatedHeckeUnitTwist
