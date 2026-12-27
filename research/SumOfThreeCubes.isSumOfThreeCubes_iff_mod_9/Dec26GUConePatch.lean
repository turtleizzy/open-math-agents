import Dec26GUConeLift
import Mathlib.Data.ZMod.Basic

/-! Lift finite conic seed data to a global row by two Chinese remainders. -/
namespace ThreeCubesResearch.GUCone

def Seed {K : Type*} [CommRing K] (n : K) : Prop :=
  ∃ w q z r v : K, q=w^3+n+3 ∧ Row n q z r v ∧
    IsUnit (3:K) ∧ IsUnit (n+3) ∧ IsUnit q ∧ IsUnit ((n+3)^2-q^3) ∧
    IsUnit (Norm (z+r) z v) ∧ Norm (z+r) z v+(z+r)=0

variable {m : ℕ} {n q w z r v x : ℤ}

theorem cast_coprime (h : IsUnit (x : ZMod m)) : IsCoprime (m:ℤ) x := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨w,hw⟩ := ZMod.intCast_surjective u
  have he : (m:ℤ) ∣ x*w-1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw,hu,sub_self]
  obtain ⟨k,hk⟩ := he
  exact ⟨-k,w,by linear_combination hk⟩

theorem patch (h : IsUnit (x : ZMod m)) (u : ℤ) (t : ZMod m) :
    ∃ y : ℤ, (y:ZMod m)=t ∧ x∣y-u := by
  obtain ⟨p,b,e⟩ := cast_coprime h
  obtain ⟨w,hw⟩ := ZMod.intCast_surjective t
  refine ⟨u+x*b*(w-u),?_,b*(w-u),by ring⟩
  rw [←hw,ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨p*(w-u),by linear_combination -(w-u)*e⟩

private theorem minus_one_cube :
    ∀ a b : ZMod 3, b=1-a → b^3+a=1 := by decide


theorem choose_q (hn : IsUnit ((n:ZMod m)+3)) (h₃ : IsUnit (3:ZMod m))
    (W : ZMod m) : ∃ q w : ℤ, (w:ZMod m)=W ∧ q=w^3+n+3 ∧
      IsCoprime q (n+3) ∧ (q:ZMod 3)=1 := by
  have p : IsUnit ((3*(n+3):ℤ):ZMod m) := by push_cast; exact h₃.mul hn
  obtain ⟨w,hw,j,hj⟩ := patch p (1-(n+3)) W
  have c : IsCoprime w (n+3) := ⟨1,1-3*j,by linear_combination hj⟩
  refine ⟨w^3+n+3,w,hw,rfl,?_,?_⟩
  · rw [add_assoc]
    simpa only [one_mul] using (show IsCoprime (w^3) (n+3) from c.pow_left).add_mul_right_left 1
  have e : (w:ZMod 3)=1-((n+3:ℤ):ZMod 3) := by
    rw [←Int.cast_one,←Int.cast_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-(n+3)*j,by push_cast;linear_combination -hj⟩
  rw [add_assoc,Int.cast_add,Int.cast_pow]
  exact minus_one_cube _ _ e

theorem Row.coprime (o : Row n q z r v)
    (hc : IsCoprime ((n+3)^2-q^3) z) : IsCoprime (Norm (z+r) z v) z := by
  obtain ⟨a,b,he⟩ := hc
  have cv : IsCoprime v z := by
    refine ⟨3*a*q^2,b+a*(-3*q^2*r-2*q*r*z^2+z^5),?_⟩
    linear_combination he + a*(q*r-z^3+n+3)*o.first + a*q^2*o.second
  have cp : IsCoprime (v^2) z := cv.pow_left
  rw [show Norm (z+r) z v=v^2+(-v*(z+r)+(z+r)^2*z)*z by unfold Norm;ring]
  exact cp.add_mul_right_left _

end ThreeCubesResearch.GUCone
