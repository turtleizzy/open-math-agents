import HBMTranslatedNormalPlane
import HBMTranslatedLatticeChart

/-! The genuine-coordinate rows of any finite set in a trace-coordinate cube
are contained in an ordinary integer cube of comparable side. This does
not enlarge the set on which the small-class cancellation is requested. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedInverseBox
open Finset Matrix HBMTranslatedNormalPlane HBMTranslatedLatticeChart HBMTranslatedPrimitiveTriples
open scoped Matrix Classical

theorem bound (A : Mat) (det : A.det≠0) : ∃ C : ℕ,1≤C ∧ ∀ (x : Vec) (H : ℕ),
    mag (A *ᵥ x)≤H → mag x≤C*H := by
  let C := 1+∑ i,∑ j,(A.adjugate i j).natAbs
  refine ⟨C,Nat.le_add_right 1 _,?_⟩
  intro x H cap;apply mag_le;intro i
  have eq := congrFun (show A.adjugate *ᵥ (A *ᵥ x)=A.det • x by rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]) i
  change _=A.det*x i at eq
  have sz : |(A.adjugate *ᵥ (A *ᵥ x)) i|≤(C:ℤ)*H := by
    calc
      _ ≤ ∑ j,|A.adjugate i j*(A *ᵥ x) j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j,|A.adjugate i j| * (H:ℤ) := by
        apply sum_le_sum;intro j _;rw [abs_mul];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [←Int.natCast_natAbs];exact_mod_cast (entry_le_mag _ j).trans cap
      _ = ((∑ j,(A.adjugate i j).natAbs:ℕ):ℤ)*H := by push_cast;simp only [Int.natCast_natAbs,sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg H)
        exact_mod_cast (single_le_sum (f:=fun i => ∑ j,(A.adjugate i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ 1)
  rw [eq,←Int.natCast_natAbs,Int.natAbs_mul] at sz
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 det)).trans (by exact_mod_cast sz)

theorem cubes (A : Mat) (det : A.det≠0) : ∃ C : ℕ,1≤C ∧ ∀ (P : Finset Vec) (z : Vec) {S : ℕ},0<S →
    (∀ x∈P,∀ i,z i≤(A *ᵥ x) i ∧ (A *ᵥ x) i<z i+S) →
    ∃ w : Vec,mag w≤C*(mag z+2*S) ∧ ∀ x∈P,∀ i,w i≤x i ∧ x i<w i+3*C*S := by
  obtain ⟨C,c1,est⟩ := bound A det
  refine ⟨C,c1,?_⟩
  intro P z S sp box
  by_cases hp : P.Nonempty
  swap
  · exact ⟨0,by simp [mag],by simp [not_nonempty_iff_eq_empty.1 hp]⟩
  obtain ⟨y,hy⟩ := hp
  let w : Vec := fun i => y i-(C*S:ℕ)
  have dist (x) (hx : x∈P) : mag (x-y)≤C*S := by
    apply est;rw [mulVec_sub];apply mag_le;intro i
    have a := box x hx i;have b := box y hy i
    change ((A *ᵥ x) i-(A *ᵥ y) i).natAbs≤S
    omega
  have origin : mag y≤C*(mag z+S) := by
    apply est;apply mag_le;intro i
    have a := box y hy i;have b := entry_le_mag z i
    omega
  refine ⟨w,mag_le (fun i => ?_),?_⟩
  · have b := (entry_le_mag y i).trans origin
    change (y i-(C*S:ℕ)).natAbs≤_
    have tr := Int.natAbs_sub_le (y i) (C*S:ℕ)
    rw [Int.natAbs_natCast] at tr
    exact tr.trans ((Nat.add_le_add_right b _).trans_eq (by ring))
  · intro x hx i
    have d := (entry_le_mag _ i).trans (dist x hx)
    change (x i-y i).natAbs≤C*S at d
    change y i-(C*S:ℕ)≤x i ∧ x i<y i-(C*S:ℕ)+3*C*S
    have p : 0<C*S := Nat.mul_pos (by omega) sp
    push_cast;zify at p d
    obtain ⟨dl,du⟩ := abs_le.1 d
    constructor <;> nlinarith only [dl,du,p]

#print axioms bound
#print axioms cubes
end ThreeCubesResearch.HBMTranslatedInverseBox
