import Dec27IDWeightNorm

/-! A relative norm of three Galois determinants with a single integral coefficient. -/

namespace ThreeCubesResearch.IDWeight
open CycleMatrix ThreeFactors NormGrid
noncomputable section

variable {θ ω β : ℂ} {n a b k : ℤ} {A B C : Vec ℤ}

def u (β ω : ℂ) := 2-β-(1+2*β)*ω
def v (β ω : ℂ) := 3+β+(1+2*β)*ω

theorem weights (hω : ω^2+ω+1=0) (hβ : 3*β^2+3*β=2) :
    3*(1/3)+u β ω+v β ω=6 ∧ (1/3)*u β ω*v β ω=3 ∧
    linear (1/3) (u β ω) (v β ω) ω=3*β ∧
    linear (1/3) (v β ω) (u β ω) ω=3*(-1-β) := by
  unfold linear u v
  refine ⟨by ring,?_,?_,?_⟩
  · linear_combination (hβ-(1+2*β)^2*hω)/3
  · rw [show ω^2= -ω-1 by linear_combination hω]
    linear_combination -2*(1+2*β)*hω
  · rw [show ω^2= -ω-1 by linear_combination hω]
    linear_combination 2*(1+2*β)*hω

def D (β ω θ : ℂ) (a b : ℤ) (A B C : Vec ℤ) :=
  (row θ ω (1/3) (u β ω) (v β ω) a b A B C).det / (3*((a:ℂ)*b)^2)

theorem expansion (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hβ : 3*β^2+3*β=2)
    (ha : a≠0) (hb : b≠0) (hl : (triple n A B C).s= -(a*b)*k) :
    D β ω θ a b A B C =
      value β θ k (-((triple n A B C).t:ℚ)/(a*b)) ((defect n a b A B C:ℚ)/(3*(a*b)^2)) := by
  obtain ⟨hs,hp,hu,hv⟩ := weights hω hβ
  have ha' : (a:ℂ)≠0 := by exact_mod_cast ha
  have hb' : (b:ℂ)≠0 := by exact_mod_cast hb
  unfold D value
  rw [determinant hθ hω hs hp,hu,hv,hl]
  push_cast
  field_simp
  ring

def test (β ω θ : ℂ) (n a b : ℤ) (A B C : Vec ℤ) : Prop :=
  a*b ∣ (triple n A B C).s ∧
  D β ω θ a b A B C * D β ω (θ*ω) a b A B C * D β ω (θ*ω^2) a b A B C = β^3*n

theorem matrix_iff (hn : n≠0) (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hβ : 3*β^2+3*β=2)
    (ha : Allowed n a) (hb : Allowed n b) (hA : a∣N n A) (hB : b∣N n B) :
    ThreeFactors.System n a b 1 A B C ↔ test β ω θ n a b A B C := by
  have ha0 : a≠0 := by have := ha.1; omega
  have hb0 : b≠0 := by have := hb.1; omega
  have hq : (a:ℚ)*b≠0 := by exact_mod_cast (mul_ne_zero ha0 hb0)
  constructor
  · intro h
    refine ⟨by rw [h.lin]; simp,?_⟩
    rw [expansion hθ hω hβ ha0 hb0 h.lin,
      expansion (CycleMatrix.next hθ hω) hω hβ ha0 hb0 h.lin,
      expansion (prev hθ hω) hω hβ ha0 hb0 h.lin,norm_iff hn hθ hω hβ,h.quad,h.balance]
    simp
  rintro ⟨⟨k,hk⟩,h⟩
  have hl : (triple n A B C).s= -(a*b)*(-k) := by rw [hk,neg_mul_neg]
  rw [expansion hθ hω hβ ha0 hb0 hl,expansion (CycleMatrix.next hθ hω) hω hβ ha0 hb0 hl,
    expansion (prev hθ hω) hω hβ ha0 hb0 hl,norm_iff hn hθ hω hβ] at h
  obtain ⟨hk',ht,he⟩ := h
  rw [hk'] at hl
  refine ⟨ha,hb,hA,hB,hl,?_,?_⟩
  · simpa [div_eq_zero_iff,hq] using ht
  · simpa [div_eq_zero_iff,hq,ha0,hb0] using he

theorem criterion (hn : ReciprocalPlane.Noncube n) (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hβ : 3*β^2+3*β=2) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔
    ∃ a b A B C, Allowed n a ∧ Allowed n b ∧ a∣N n A ∧ b∣N n B ∧ test β ω θ n a b A B C := by
  have h0 : n≠0 := by simpa using hn 0
  rw [ThreeFactors.criterion hn]
  constructor
  · rintro ⟨a,b,A,B,C,h⟩
    exact ⟨a,b,A,B,C,h.left,h.right,h.divA,h.divB,
      (matrix_iff h0 hθ hω hβ h.left h.right h.divA h.divB).mp h⟩
  rintro ⟨a,b,A,B,C,ha,hb,hA,hB,h⟩
  exact ⟨a,b,A,B,C,(matrix_iff h0 hθ hω hβ ha hb hA hB).mpr h⟩

#print axioms weights
#print axioms expansion
#print axioms matrix_iff
#print axioms criterion

end
end ThreeCubesResearch.IDWeight
