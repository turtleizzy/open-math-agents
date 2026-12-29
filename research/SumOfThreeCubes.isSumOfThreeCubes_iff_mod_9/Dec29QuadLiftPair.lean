import Dec29QuadLiftVector
import Dec29QuadLiftShort

/-! Two independent short tangent directions at every modular root. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

structure Pair (A U V : Vec) : Prop where
  independent : cross U V≠0
  left : polar U A = 0
  right : polar V A = 0

variable {A U V : Vec} {a b c d : ℤ}

theorem Pair.change (p : Pair A U V) (u : a*d-b*c≠0) :
    Pair A (mix a b U V) (mix c d U V) := by
  refine ⟨QuadLift.independent p.independent u,?_,?_⟩ <;> simp [mix_polar,p.left,p.right]

theorem Pair.two (p : Pair A U V) {δ : ℤ} (neg : δ<0) :
    ∃ C : ℤ, 0< C ∧ ∀ (B : ℕ) (t : ℤ) (R : Vec),
      0< B → (B:ℤ)∣t^2-δ → (B:ℤ)∣polar U R+t*polar V R →
        ∃ H J : Vec, Pair A H J ∧ Box (C*B.sqrt) H ∧ Box (C*B.sqrt) J ∧
          (B:ℤ)∣polar H R ∧ (B:ℤ)∣polar J R := by
  obtain ⟨u,up,x⟩ := Box.bound U
  obtain ⟨v,vp,y⟩ := Box.bound V
  have r : 1≤ |δ| := by rw [abs_of_neg neg];omega
  refine ⟨u+|δ| *v,by positivity,?_⟩
  intro B t R b d f
  obtain ⟨s,w,ne,hs,hw,e⟩ := short B b t
  refine ⟨_,_,p.change (nonsingular neg ne),?_,?_,mix_tangent f e,mix_tangent f (rotate d e)⟩
  · intro i
    refine (x.mix y s w i).trans ?_
    rw [add_mul,mul_comm u,mul_comm (|δ| *v),mul_left_comm (B.sqrt:ℤ) |δ|]
    exact add_le_add (mul_le_mul_of_nonneg_right hs up.le)
      ((mul_le_mul_of_nonneg_right hw vp.le).trans (le_mul_of_one_le_left (by positivity) r))
  · intro i
    refine (x.mix y w (δ*s) i).trans ?_
    rw [abs_mul,add_mul,mul_comm u,mul_comm (|δ| *v),mul_left_comm (B.sqrt:ℤ) |δ|,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hw up.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs vp.le) (abs_nonneg _))

#print axioms Pair.change
#print axioms Pair.two

end ThreeCubesResearch.QuadLift
