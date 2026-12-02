import HBMTranslatedCrossChart
import Mathlib.LinearAlgebra.CrossProduct

/-! An ideal may be primitive in its own integral basis while its image
in the trace lattice has content greater than one. Reduction modulo the
index-corrected modulus gives a unique unit and preserves the small
residue constraints of HBM 2004 §5 at the original Fourier modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIndexedWedge
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedLatticeChart HBMTranslatedLatticeBox
open scoped Matrix Classical

def bad (A : Mat) (n : ℕ) := n.gcd (A.det.natAbs^2)
def red (A : Mat) (n : ℕ) := n/bad A n

theorem moduli (A : Mat) {n : ℕ} (np : 0<n) (det : A.det≠0) :
    0< red A n ∧ red A n*bad A n=n ∧ bad A n≤A.det.natAbs^2 := by
  have kp : 0<bad A n := Nat.gcd_pos_of_pos_left _ np
  have kd : bad A n∣n := Nat.gcd_dvd_left ..
  exact ⟨Nat.div_pos (Nat.le_of_dvd np kd) kp,Nat.div_mul_cancel kd,
    Nat.le_of_dvd (pow_pos (Int.natAbs_pos.2 det) _) (Nat.gcd_dvd_right ..)⟩

theorem unique_unit (A : Mat) {n : ℕ} (np : 0<n) (x y : Vec)
    (px : content x=1) (py : content y=1) (h : minors n (A *ᵥ x) (A *ᵥ y)) :
    ∃! u : (ZMod (red A n))ˣ,∀ i,(u:ZMod (red A n))*(x i:ZMod (red A n))=y i := by
  obtain ⟨b,bz⟩ := bezout x px
  obtain ⟨c,cz⟩ := bezout y py
  exact (HBMTranslatedWedge.modular _ x y b c bz cz).1 (HBMTranslatedCrossChart.pull np A x y h)

theorem integer_lift {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (x y : Vec)
    (eq : ∀ i,(u:ZMod m)*(x i:ZMod m)=y i) :
    ∃ z : Vec,y=((u:ZMod m).val:ℤ) • x+(m:ℤ) • z := by
  have dvd (i) : (m:ℤ)∣y i-((u:ZMod m).val:ℤ)*x i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,eq,sub_self]
  choose z hz using dvd
  refine ⟨z,funext (fun i => ?_)⟩
  change y i=((u:ZMod m).val:ℤ)*x i+(m:ℤ)*z i
  linarith only [hz i]

theorem proportional (x z : Vec) (l m : ℤ) : x ⨯₃ (l • x+m • z)=m • (x ⨯₃ z) := by
  rw [map_add,map_smul,map_smul,cross_self,smul_zero,zero_add]

theorem translation (x z h : Vec) (l m c : ℤ) :
    (x+c • h) ⨯₃ (l • (x+c • h)+m • z)=x ⨯₃ (l • x+m • z)+(m*c) • (h ⨯₃ z) := by
  rw [proportional,proportional]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,mul_smul]

/-- A cleared trace face is a bilinear pairing of a wedge with one of its
two input rows. Its phase is constant along the needed translation orbit
modulo mc, including for noncoprime m and c. The modulus c may incorporate
the entire lost index factor. -/
theorem trace_stable (B : Vec→ₗ[ℤ]Vec→ₗ[ℤ]ℤ) (x z h s w : Vec) (l m c : ℤ) :
    m*c ∣ B ((x+c • h) ⨯₃ (l • (x+c • h)+m • z)) (s+c • w)-B (x ⨯₃ (l • x+m • z)) s := by
  refine ⟨B (x ⨯₃ z) w + B (h ⨯₃ z) s+c*B (h ⨯₃ z) w,?_⟩
  rw [translation,proportional]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- The trace-chart wedge itself retains its full original divisibility.
This uses the same translation as the cleared trace faces. -/
theorem wedge_stable (x z h : Vec) (l m c : ℤ) (k : ℤ) (factor : k∣m*c) :
    (∀ i,k∣((x+c • h) ⨯₃ (l • (x+c • h)+m • z)) i) ↔
    ∀ i,k∣(x ⨯₃ (l • x+m • z)) i := by
  rw [translation]
  have each (i) : k∣m*c*(h ⨯₃ z) i := dvd_mul_of_dvd_left factor _
  constructor <;> intro h' i
  · exact (dvd_add_left (each i)).1 (h' i)
  · exact dvd_add (h' i) (each i)

#print axioms unique_unit
#print axioms integer_lift
#print axioms trace_stable
#print axioms wedge_stable
end ThreeCubesResearch.HBMTranslatedIndexedWedge
