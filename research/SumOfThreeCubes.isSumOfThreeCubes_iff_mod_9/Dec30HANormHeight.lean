import Dec30HANorm

/-! A lower bound for the height of a representative at two coprime moduli, including exact integral points. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y V W U : Vec} {t : ℤ}

def normFactor (n D : ℤ) (A : Vec) :=
  (2*sz (axis n D A))^2 + (-disc D)*D^2*(2*sz (QuadLift.base A))^2

theorem normFactor_nonneg (h : Good n D A) : 0 ≤ normFactor n D A := by
  have d := neg_pos.mpr (negative h.big)
  unfold normFactor
  positivity

theorem norm_bound (h : Good n D A) (U : Vec) (l : Fin 3) :
    normCoord n D A U l ≤ normFactor n D A*sz U^2 := by
  have e (V : Vec) : cross V U l ^ 2 ≤ (2*sz V)^2*sz U^2 := by
    rw [←mul_pow,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((coord _ _).trans (cross_sz _ _)) _
  have d := neg_pos.mpr (negative h.big)
  unfold normCoord normFactor
  rw [mul_pow,←mul_assoc,add_mul,mul_assoc ((-disc D)*D^2)]
  exact add_le_add (e _) (mul_le_mul_of_nonneg_left (e _) (by positivity))

theorem Anchor.size (x : Anchor n) :
    ∃ E : ℤ, 0 < E ∧ ∀ {q g B r a b : ℕ} {X : Vec},
      Cut x.D q g B → Cut x.D r a b → Hit n x.points q X → Hit n x.points r X →
      q.Coprime r → ((q:ℤ)*g)*((r:ℤ)*a) ≤ E*(1+sz X)^2 := by
  have f := normFactor_nonneg x.good
  let L := |x.D|+sz x.A
  refine ⟨1+normFactor n x.D x.A*L^2,by positivity,?_⟩
  intro q g B r a b X s s' u v c
  obtain ⟨l,p⟩ := norm_nonzero x.good X
  have d : sz (x.D • X - x.A) ≤ L*(1+sz X) := by
    apply (sub_sz _ _).trans
    rw [sc_sz]
    unfold L
    nlinarith only [mul_nonneg (sz_nonneg x.A) (sz_nonneg X),abs_nonneg x.D]
  refine (Int.le_of_dvd p (x.norm_joint s s' u v c l)).trans ((norm_bound x.good _ _).trans ?_)
  rw [add_mul,mul_assoc]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sz_nonneg _) d _) f

#print axioms norm_bound
#print axioms Anchor.size

end
end ThreeCubesResearch.HA
