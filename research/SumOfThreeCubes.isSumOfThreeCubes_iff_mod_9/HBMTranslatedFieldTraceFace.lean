import HBMTranslatedTraceSlope
import HBMTranslatedLinearFace
import HBMTranslatedTraceCross
import Mathlib.RingTheory.Discriminant

/-! The five-dimensional count for a trace boundary of HBM 2002 (6.4).
The matrices come from the actual cubic-field coordinates and trace duals.
The shift in the value strip is entirely arbitrary. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedFieldTraceFace
open Finset Matrix Module HBMTranslatedTraceGradient HBMTranslatedTraceSlope HBMTranslatedPrimitiveTriples
open scoped Matrix Classical
variable {K : Type*} [Field K] [NumberField K]

abbrev Basis3 (K : Type*) [Field K] [NumberField K] := Basis (Fin 3) ℚ K
abbrev Label (K : Type*) [Field K] [NumberField K] := Fin 3 ≃ (K→ₐ[ℚ]ℂ)
def matrix (e : Label K) (v : Basis3 K) : M3 ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ v e
def emb (e : Label K) (x : K) : V3 ℂ := fun i => e i x

theorem matrix_entry (e : Label K) (v : Basis3 K) (i j : Fin 3) : matrix e v i j=e j (v i) := rfl

theorem det_ne_zero (e : Label K) (v : Basis3 K) : (matrix e v).det≠0 := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ v e
  intro z
  rw [←show matrix e v=Algebra.embeddingsMatrixReindex ℚ ℂ v e from rfl,z,zero_pow (by decide : 2≠0)] at h
  exact ((map_ne_zero (algebraMap ℚ ℂ)).2 (Algebra.discr_not_zero_of_basis ℚ v)) h

def traceRow (v : Basis3 K) (α w : K) : V3 ℂ := fun j => algebraMap ℚ ℂ (Algebra.trace ℚ K (α*w*v j))

theorem row (e : Label K) (v w : Basis3 K) (β : K) (i : Fin 3) :
    (emb e β*(matrix e w) i) ᵥ* (matrix e v)ᵀ=traceRow v β (w i) := by
  funext j
  dsimp only [traceRow,vecMul,dotProduct,emb,Pi.mul_apply,transpose_apply]
  rw [trace_eq_sum_embeddings]
  exact (sum_congr rfl (fun k _ => by simp only [matrix_entry,map_mul])).trans
    (e.sum_comp (fun σ => σ (β*w i*v j)))

def value (v w : Basis3 K) (β γ : K) := traceRow v β (w.traceDual 0) ⬝ᵥ
    ((traceRow v β (w.traceDual 2)) ⨯₃ (traceRow v γ (w.traceDual 2)))

theorem value_eq (e : Label K) (v w : Basis3 K) (β γ : K) :
    h (matrix e v)ᵀ (matrix e w.traceDual) (emb e β) (emb e γ)=value v w β γ := by
  simp only [h,row,value]

theorem reconstruct (e : Label K) (b : Basis3 K) (x : Vec) :
    (matrix e b)ᵀ *ᵥ (fun i => (x i:ℂ))=emb e (HBMTranslatedTraceCross.fieldVector b x) := by
  funext j
  simp only [emb,HBMTranslatedTraceCross.fieldVector,map_sum,Algebra.smul_def,mulVec,dotProduct,transpose_apply,matrix_entry]
  apply sum_congr rfl
  intro i _
  rw [eq_ratCast,Rat.cast_intCast,mul_comm,map_mul,map_intCast]

/-- Count lattice cube vertices at distance `H*T²` in value from a trace
boundary. The origin-shifted level is arbitrary, and each of the three
bases is an actual basis of the same number field. -/
theorem face (e : Label K) (v w b : Basis3 K) {B H : ℝ} (bp : 0<B) (hp : 0≤H) :
    ∃ R : ℕ,∀ (T : ℕ),0<T → ∀ (U : Finset (Vec×Vec)) (z : ℂ),
      (∀ p∈U,∀ i,(p.1 i).natAbs≤T ∧ (p.2 i).natAbs≤T) →
      (∀ p∈U,B*(T:ℝ)^3≤‖∏ i,emb e (HBMTranslatedTraceCross.fieldVector b p.1) i‖) →
      (∀ p∈U,‖value v w (HBMTranslatedTraceCross.fieldVector b p.1) (HBMTranslatedTraceCross.fieldVector b p.2)-z‖≤H*(T:ℝ)^2) →
      U.card≤(2*T+1)^5*(R+1) := by
  let Z := (matrix e b)ᵀ
  let V := (matrix e v)ᵀ
  let W := matrix e w.traceDual
  let A := 1+∑ i,∑ j,‖Z i j‖
  have ap : 0<A := by dsimp only [A];positivity
  have vz : V.det≠0 := by simpa only [V,det_transpose] using det_ne_zero e v
  have zz : Z.det≠0 := by simpa only [Z,det_transpose] using det_ne_zero e b
  have nz (i) : W 2 i≠0 := (map_ne_zero (e i)).2 (w.traceDual.ne_zero 2)
  obtain ⟨c,cp,lower⟩ := lower V W Z vz (det_ne_zero e w.traceDual) zz nz ap bp
  let R := ⌈2*H/c⌉₊
  refine ⟨R,?_⟩
  intro T tp U z ht nr thin
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  let a (x : Vec) := coeff V W Z (emb e (HBMTranslatedTraceCross.fieldVector b x))
  have wid : 2*(H*(T:ℝ)^2)≤(c*(T:ℝ)^2)*R := by
    have le := (div_le_iff₀ cp).1 (Nat.le_ceil (2*H/c))
    change 2*H≤(R:ℝ)*c at le
    nlinarith only [mul_le_mul_of_nonneg_right le (sq_nonneg (T:ℝ))]
  apply HBMTranslatedLinearFace.pairs U T R z a (mul_pos cp (sq_pos_of_pos tr)) wid _ ht _
  · intro x hx
    obtain ⟨p,hp,e⟩ := mem_image.1 hx
    change p.1=x at e
    subst x
    apply lower _ _ tr _ (nr p hp)
    intro i
    rw [←reconstruct]
    have S : ∑ j,‖Z i j‖≤∑ k,∑ j,‖Z k j‖ := single_le_sum (f:=fun k => ∑ j,‖Z k j‖) (fun k _ => sum_nonneg (fun _ _ => norm_nonneg _)) (mem_univ i)
    calc
      _ ≤ ∑ j,‖Z i j‖*T := norm_sum_le_of_le (f:=fun j => Z i j*(p.1 j:ℂ)) _ (fun j _ => by
        rw [norm_mul,Complex.norm_intCast];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le.2 (ht p hp j).1 : ((p.1 j).natAbs:ℝ)≤T))
      _ ≤ A*T := by rw [←sum_mul];gcongr;dsimp [A];linarith
  · intro p hp
    have eq := expansion V W Z (emb e (HBMTranslatedTraceCross.fieldVector b p.1)) (fun i => (p.2 i:ℂ))
    rw [show Z *ᵥ (fun i => (p.2 i:ℂ))=_ from reconstruct e b p.2,value_eq] at eq
    dsimp [HBMTranslatedLinearFace.eval,a]
    rw [←eq];exact thin p hp

#print axioms face
end ThreeCubesResearch.HBMTranslatedFieldTraceFace
