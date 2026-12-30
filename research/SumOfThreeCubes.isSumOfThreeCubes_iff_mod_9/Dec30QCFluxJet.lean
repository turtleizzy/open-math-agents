import Dec30QCFluxCount

/-! Existence and degree of every differentiated row. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {p q : ℕ → Poly} {R T : Poly}


def action (l m : ℚ) (i : ℕ) (R T P Q : Poly) : Poly :=
  D l m*derivative P+(R-i*derivative (D l m))*P + T*Q

theorem Jet.opP (s : Jet l m p q) (i : ℕ) :
    C ((i:ℚ)+1)*p (i+1) = action l m i (-B l m) (-U l m) (p i) (q i) := by
  rw [map_add,map_natCast,map_one,s.rowP]
  unfold action
  ring

theorem Jet.opQ (s : Jet l m p q) (i : ℕ) :
    C ((i:ℚ)+1)*q (i+1) = action l m i (V l m-B l m) (W l m) (q i) (p i) := by
  rw [map_add,map_natCast,map_one,s.rowQ]
  rfl

def stream (l m : ℚ) (P Q : Poly) : ℕ → Poly × Poly
  | 0 => (P,Q)
  | i+1 =>
    let z := stream l m P Q i
    (C ((i:ℚ)+1)⁻¹*action l m i (-B l m) (-U l m) z.1 z.2,
      C ((i:ℚ)+1)⁻¹*action l m i (V l m-B l m) (W l m) z.2 z.1)

theorem jets (l m : ℚ) (P Q : Poly) :
    ∃ p q, Jet l m p q ∧ p 0=P ∧ q 0=Q := by
  refine ⟨fun i => (stream l m P Q i).1,fun i => (stream l m P Q i).2,?_,rfl,rfl⟩
  have e (i : ℕ) : ((i:Poly)+1)*C ((i:ℚ)+1)⁻¹=1 := by
    have h : (i:Poly)+1=C ((i:ℚ)+1) := by rw [map_add,map_natCast,map_one]
    rw [h,←map_mul,mul_inv_cancel₀ (by positivity),map_one]
  constructor <;> intro i <;> simp only [stream,←mul_assoc,e,one_mul] <;>
    unfold action <;> ring

theorem action_degree (hd : 0 < d)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hr : R.natDegree ≤ 5) (ht : T.natDegree ≤ 5) :
    (action l m i R T P Q).natDegree ≤ d+5 := by
  have he := degree_D l m
  have hx := natDegree_mul_le (p:=D l m) (q:=derivative P)
  have hy := natDegree_mul_le (p:=(i:Poly)) (q:=derivative (D l m))
  rw [natDegree_derivative] at hx hy
  rw [natDegree_natCast] at hy
  have hz := natDegree_sub_le R ((i:Poly)*derivative (D l m))
  have hu := natDegree_mul_le (p:=R-(i:Poly)*derivative (D l m)) (q:=P)
  have hv := natDegree_mul_le (p:=T) (q:=Q)
  unfold action
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le <;> omega
  omega

theorem Jet.degree (s : Jet l m p q) (hd : 0 < d)
    (hp : (p 0).natDegree ≤ d) (hq : (q 0).natDegree ≤ d) (i : ℕ) :
    (p i).natDegree ≤ d+5*i ∧ (q i).natDegree ≤ d+5*i := by
  induction i with
  | zero => simpa using And.intro hp hq
  | succ i ih =>
    rw [show d+5*(i+1)=d+5*i+5 by omega]
    have he : (i:ℚ)+1≠0 := by positivity
    constructor
    · rw [← natDegree_C_mul he,s.opP]
      exact action_degree (by omega) ih.1 ih.2
        (by simpa using degree_B l m) (by simpa using degree_U l m)
    rw [← natDegree_C_mul he,s.opQ]
    exact action_degree (by omega) ih.2 ih.1
      ((natDegree_sub_le _ _).trans (max_le (degree_V l m) (degree_B l m)))
      ((degree_W l m).trans (by decide))

#print axioms jets
#print axioms Jet.degree

end
end Flux

end ThreeCubesResearch.QC
