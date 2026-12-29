import Dec29RootBarrierThree

/-! Size relations shared by the three scales and the cost of detecting a nonzero projection. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven

def budget (A : Vec) (D : ℤ) (E : ℕ) :=
  3*cost A E*(|D| *(2*(E:ℤ)+1)^2+sz A)

variable {n D : ℤ} {A v X : Vec} {T : ℕ → Vec} {E B H K L g S q : ℕ}

theorem budget_nonneg (A : Vec) (D : ℤ) (E : ℕ) : 0≤ budget A D E := by
  have := sz_nonneg A
  have := cost_pos A E
  unfold budget
  positivity

theorem Scales.leB (s : Scales D A E B H K L) : K≤ B := by
  have l : 1≤ H := s.hp
  have r : 1≤ L := s.lp
  rw [s.eq]
  simpa using Nat.mul_le_mul (Nat.mul_le_mul_right K l) r

theorem limits (s : Scales D A E B H K L)
    (e : range E B H K g S) :
    0< g ∧ g≤(2*E+1)*B ∧ 0< S ∧ S≤ B := by
  have b := s.bp
  have x := s.leB
  have y := s.hp
  have t := s.kp
  have a := s.le
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨l,r,rfl⟩
  · exact ⟨by omega,by nlinarith,by decide,by omega⟩
  · exact ⟨by decide,by nlinarith,t,x⟩
  · exact ⟨by omega,r.trans (Nat.mul_le_mul_left _ x),y,a.trans x⟩

theorem within (p : 0< B) (up : q≤(2*E+1)*B*B)
    (s : 0< S) (bv : (S:ℤ)*sz v≤ cost A E*(B:ℤ)) (x : sz X≤(q:ℤ)^2) :
    |dot v (D • X-A)|≤ budget A D E*(B:ℤ)^5 := by
  have c := cost_pos A E
  have h := sz_nonneg v
  have g : sz v≤ cost A E*(B:ℤ) :=
    (le_mul_of_one_le_left h (by omega : (1:ℤ)≤ S)).trans bv
  have y : (q:ℤ)≤(2*(E:ℤ)+1)*B*B := by exact_mod_cast up
  have i : 1≤(B:ℤ)^4 := one_le_pow₀ (by omega)
  have z : sz (D • X-A)≤(|D| *(2*(E:ℤ)+1)^2+sz A)*(B:ℤ)^4 := by
    apply (sub_sz _ _).trans
    rw [sc_sz]
    have e := x.trans (pow_le_pow_left₀ (by positivity) y 2)
    linarith [mul_le_mul_of_nonneg_left e (abs_nonneg D),mul_le_mul_of_nonneg_left i (sz_nonneg A)]
  apply (dot_le _ _).trans
  unfold budget
  have j := mul_le_mul g z (sz_nonneg _) (by positivity)
  linarith

#print axioms limits
#print axioms within

end ThreeCubesResearch.RootBarrier
