import Dec29FXWildDescent
import Dec29FXWildDigits

/-! Extract the second congruence from the prescribed nonzero quotient. -/
namespace ThreeCubesResearch.FX.WildTwo
open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
namespace Reduction

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
variable (r : Reduction K) {U D Z N A H B W u d L J h : K}

theorem final_peel {V : K} (v : V = W+A^3*B) (eh : H=h^3)
    (ne : r.f H ≠ 0) (dv : r.f (h^2) ∣ r.f V) (dd : r.f H ∣ r.f d)
    (f : digit N A H B W u d L J) :
    r.f (H^2) ∣ r.f (N+4*A^3*B*V^2-4*A^6*B^2*V+A^9*B^3) := by
  obtain ⟨x,y,hx⟩ := r.lift_mul dv
  obtain ⟨z,t,hz⟩ := r.lift_mul dd
  have px : ∃ k, V^3=H^2*x^3+9*k := by
    refine ⟨h^4*x^2*y+3*h^2*x*y^2+3*y^3,?_⟩
    rw [hx,eh]
    ring
  have pd : ∃ s, d^2=H^2*z^2+3*s := by
    exact ⟨2*H*z*t+3*t^2,by rw [hz];ring⟩
  obtain ⟨k,hk⟩ := px
  obtain ⟨s,hs⟩ := pd
  have e : 3*(N+4*A^3*B*V^2-4*A^6*B^2*V+A^9*B^3) =
      H^2*(4*H*L*B^2-4*A*B*W^2+24*B*H*u*d) +4*V^3+12*B*A^3*d^2+9*J := by
    unfold digit at f
    rw [v]
    linear_combination f
  refine r.peel (y:=4*H*L*B^2-4*A*B*W^2+24*B*H*u*d+4*x^3+12*B*A^3*z^2)
    (z:=4*k+4*B*A^3*s+J) (by rw [map_pow];exact pow_ne_zero _ ne) ?_
  rw [hk,hs] at e
  linear_combination e

theorem impossible (ha : (r.f H).natDegree ≠ 0) (co : IsCoprime (r.f H) (r.f A))
    (eh : H = h^3) (hb : r.f B = 1)
    {n : F} (hn : n ≠ 0) (en : r.f N = C n)
    (l : H^3*u+2*A^3*d+A^2*H*W=3*L)
    (f : digit N A H B W u d L J) : False := by
  have e := r.shifted f hb
  have dv : r.f (h^2) ∣ r.f (W+A^3*B) := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    rw [map_pow,map_add,map_mul,map_pow,hb,mul_one,←pow_mul,mul_comm (2:ℕ),pow_mul,←map_pow,←eh]
    convert dvd_add ((pow_dvd_pow (r.f H) (by decide : 2 ≤ 3)).trans e)
      (dvd_mul_left (r.f H^2) (r.f A*r.f W^2)) using 1
    ring
  have dd : r.f H ∣ r.f d := by
    have eq := congrArg r.f l
    simp only [map_add,map_mul,map_pow,r.cast_three,r.cast_two,neg_one_mul,zero_mul] at eq
    apply (co.pow_right (n:=3)).dvd_of_dvd_mul_left
    refine ⟨r.f H^2*r.f u+r.f A^2*r.f W,?_⟩
    linear_combination -eq
  have ne : r.f H ≠ 0 := by intro z; simp [z] at ha
  have lp := r.final_peel rfl eh ne dv dd f
  simp only [map_add,map_sub,map_mul,map_pow,en,hb,r.cast_four,one_mul,mul_one,one_pow] at lp
  exact ha (exclude hn co rfl e lp)

#print axioms final_peel
#print axioms impossible
end Reduction
end ThreeCubesResearch.FX.WildTwo
