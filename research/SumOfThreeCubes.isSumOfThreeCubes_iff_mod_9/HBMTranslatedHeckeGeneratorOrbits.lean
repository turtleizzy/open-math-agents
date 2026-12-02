import HBMTranslatedHeckeClassRatio

/-! Nonzero elements in an arbitrary integral ideal J correspond to
a chosen generator for each ideal in the inverse class times a unique
unit. This parametrizes the entire integral lattice including all unit
translates outside the fundamental cone. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGeneratorOrbits
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClassRatio
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

abbrev Nonzero := {x : J.val // x.val≠0}

def base (I : ClassIdeals K J) : idealSet K J := (classEquiv K J).symm (I,1)

theorem base_repr (I : ClassIdeals K J) : represented K J (base J I)=I.val :=
  congrArg (fun z : ClassIdeals K J × NumberField.Units.torsion K => z.1.val)
    ((classEquiv K J).apply_symm_apply (I,1))

def span (x : Nonzero J) : NZ K :=
  ⟨Ideal.span {x.val.val},mem_nonZeroDivisors_iff_ne_zero.2 (by
    change Ideal.span {x.val.val}≠⊥;rw [Ne,Ideal.span_singleton_eq_bot];exact x.property)⟩

theorem divides (x : Nonzero J) : J∣span J x :=
  nonZeroDivisors_dvd_iff_dvd_coe.2 (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 x.val.property))

def associatedIdeal (x : Nonzero J) : NZ K := (Equiv.dvd J).symm ⟨span J x,divides J x⟩

theorem generated (x : Nonzero J) : J*associatedIdeal J x=span J x :=
  congrArg Subtype.val ((Equiv.dvd J).apply_symm_apply ⟨span J x,divides J x⟩)

def target (x : Nonzero J) : ClassIdeals K J :=
  ⟨associatedIdeal J x,by
    have p : ClassGroup.mk0 (span J x)=1 :=
      (ClassGroup.mk0_eq_one_iff (span J x).property).2 ⟨x.val.val,rfl⟩
    rw [←generated,map_mul] at p
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using p)⟩

def multiply (z : ClassIdeals K J × (𝓞 K)ˣ) : Nonzero J :=
  ⟨⟨z.2*(generator K J (base J z.1)).val,J.val.mul_mem_left _ (generator K J _).property⟩,
    mul_ne_zero z.2.ne_zero (nonzero _)⟩

theorem same (I : ClassIdeals K J) (u : (𝓞 K)ˣ) : target J (multiply J (I,u))=I := by
  apply Subtype.ext
  apply mul_left_cancel (a:=J)
  rw [show (target J (multiply J (I,u))).val=associatedIdeal J (multiply J (I,u)) from rfl,generated]
  apply Subtype.ext
  change Ideal.span {(u:𝓞 K)*(generator K J (base J I)).val}=J.val*I.val.val
  rw [←base_repr J I,represented_generator]
  apply Ideal.span_singleton_eq_span_singleton.2
  exact (associated_unit_mul_left _ _ u.isUnit)

theorem unique : Function.Bijective (multiply J) := by
  constructor
  · rintro ⟨I,u⟩ ⟨I',v⟩ h
    have eq := congrArg (target J) h
    simp only [same] at eq
    subst I'
    have prod := congrArg (fun a : Nonzero J => a.val.val) h
    congr 1
    exact Units.ext (mul_right_cancel₀ (nonzero (base J I)) prod)
  · intro x
    let I := target J x
    have ss : Ideal.span {(generator K J (base J I)).val}=Ideal.span {x.val.val} := by
      rw [←represented_generator,base_repr]
      exact congrArg Subtype.val (generated J x)
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.1 ss
    refine ⟨(I,u),Subtype.ext (Subtype.ext ?_)⟩
    simpa [multiply,mul_comm] using hu

def equiv : (ClassIdeals K J × (𝓞 K)ˣ)≃Nonzero J := Equiv.ofBijective _ (unique J)

#print axioms unique
end ThreeCubesResearch.HBMTranslatedHeckeGeneratorOrbits
