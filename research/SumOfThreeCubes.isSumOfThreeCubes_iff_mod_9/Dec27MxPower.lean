import Dec27QuadOrdinary
import Dec27MxHesse

/-! Elementary lifting at a composite modulus. A common factor in the
derivative is paid for twice in the precision, once in the increment. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {m A B C i w y k n : ℤ}

theorem solve_mul (hb : IsCoprime m B) (i : ℤ) :
    ∃ x : ℤ, B*x ≡ i [ZMOD m] := by
  obtain ⟨v,hv⟩ := inverse_mod hb
  exact ⟨v*i,by rw [←mul_assoc];simpa only [one_mul] using hv.mul_right i⟩

theorem contract (hb : IsCoprime m B) (A C i : ℤ) (j : ℕ) :
    ∃ t : ℤ, m^j ∣ i+B*t+m*(A*t^2+C*t^3) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨x,hx⟩ := solve_mul (hb.pow_left (m:=j+1)) (-i-m*(A*t^2+C*t^3))
    have he : x ≡ t [ZMOD m^j] := by
      apply cancel hb.pow_left
      refine (hx.of_dvd (pow_dvd_pow _ (Nat.le_succ _))).trans (Int.modEq_iff_dvd.mpr ?_)
      rw [show B*t-(-i-m*(A*t^2+C*t^3))=i+B*t+m*(A*t^2+C*t^3) by ring]
      exact ht
    have e : m*(A*x^2+C*x^3) ≡ m*(A*t^2+C*t^3) [ZMOD m^(j+1)] := by
      rw [pow_succ']
      exact (((he.pow 2).mul_left A).add ((he.pow 3).mul_left C)).mul_left'
    refine ⟨x,Int.modEq_zero_iff_dvd.mp (((hx.add_left i).add e).trans ?_)⟩
    apply from_eq
    ring

def UnitPart (m A x : ℤ) : Prop := ∃ u, IsCoprime m u ∧ x=A*u

theorem UnitPart.change {x x' : ℤ} (h : UnitPart m A x) (e : x' ≡ x [ZMOD A*m]) :
    UnitPart m A x' := by
  obtain ⟨u,hu,eu⟩ := h
  rw [eu] at e
  obtain ⟨v,ev,hv⟩ := cut e
  exact ⟨v,coprime_mod hv hu,ev.symm⟩

theorem UnitPart.lift (h : UnitPart m A B) (hi : A^2*m∣i) (c d : ℤ) (j : ℕ) :
    ∃ t : ℤ, m∣t ∧ m^j∣i+B*t+c*t^2+d*t^3 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨l,el⟩ := hi
  obtain ⟨v,hv⟩ := contract hu c (d*A*m) l j
  refine ⟨A*m*v,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,?_⟩
  rw [el,show A^2*m*l+A*u*(A*m*v)+c*(A*m*v)^2+d*(A*m*v)^3=
    A^2*m*(l+u*v+m*(c*v^2+d*A*m*v^3)) by ring]
  exact dvd_mul_of_dvd_right hv _

def W (n k w y : ℤ) := 3*w^2-3*(n+2*k)*y
def Y (n k w y : ℤ) := -3*(n+3*k)*y^2-3*(n+2*k)*w

def Smooth (m A n k w y : ℤ) := UnitPart m A (W n k w y) ∨ UnitPart m A (Y n k w y)

theorem Smooth.lift (h : Smooth m A n k w y) (ht : A^2*m∣T n k w y) (j : ℕ) :
    ∃ w' y' : ℤ, w' ≡ w [ZMOD m] ∧ y' ≡ y [ZMOD m] ∧ m^j∣T n k w' y' := by
  rcases h with h|h
  · obtain ⟨t,dt,hv⟩ := h.lift ht (3*w) 1 j
    refine ⟨w+t,y,Int.modEq_iff_dvd.mpr (by simpa using dt),Int.ModEq.refl _,?_⟩
    rwa [show T n k (w+t) y=T n k w y+W n k w y*t+3*w*t^2+1*t^3 by unfold T W;ring]
  obtain ⟨t,dt,hv⟩ := h.lift ht (-3*(n+3*k)*y) (-(n+3*k)) j
  refine ⟨w,y+t,Int.ModEq.refl _,Int.modEq_iff_dvd.mpr (by simpa using dt),?_⟩
  rwa [show T n k w (y+t)=T n k w y+Y n k w y*t+ -3*(n+3*k)*y*t^2+
    -(n+3*k)*t^3 by unfold T Y;ring]

#print axioms Smooth.lift
end ThreeCubesResearch.GUCone.Approx.Fixed
