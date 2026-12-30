import Dec30SupportProject

/-! Lift the projection to all products coprime to the fixed progression step. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

theorem coprime (pe : p∣E) (le : ℓ∣E) (c : E.Coprime g) (s : Smooth p ℓ B) :
    IsCoprime (g:ℤ) (B:ℤ) := by
  obtain ⟨i,j,rfl⟩ := s
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  exact ((c.of_dvd_left pe).symm.pow_right i).mul_right ((c.of_dvd_left le).symm.pow_right j)

theorem exclusion (f : Fixed n D A E T) (pe : p∣E) (le : ℓ∣E) (h : Frozen b D A T) (pb : 0< b)
    (K : ℤ) (kn : 0≤ K) : ∃ N : ℕ, ∀ X : ℕ, N≤ X → Smooth p ℓ X →
      ∀ w : ℕ, 0< w → X^(depth b)∣w → Cut D A (T w) (X^(depth b)) → Unavailable b A (T w) E X K := by
  have wn := weight_nn A
  obtain ⟨L,y⟩ := h ((Switch.weight A*K)^(10*b)) (by positivity)
  refine ⟨L+(|coeff A 0|^2*K).natAbs+1,?_⟩
  intro X xl be w wp wb r m j z nz mark u d g G k hu a c lg dv pg kz lm lj lk
  let B := X^(depth b)
  have x : 0< X := by omega
  have bp : 0< B := pow_pos x _
  have gp : 0< g := (pow_pos x d).trans_le lg
  have small : X≤ X^(depth b) :=
    (pow_one X).symm.le.trans (pow_le_pow_right₀ (by omega) (scale_eqs pb).1)
  have ql : L≤ g*B := (show L≤ X by omega).trans (small.trans (Nat.le_mul_of_pos_left B gp))
  have co : IsCoprime (g:ℤ) (B:ℤ) := coprime pe le c (be.pow _)
  obtain ⟨t,r1,r2,r3⟩ := mark
  have cd : (B:ℤ)∣k-G*(t*T w 0^2) := by
    rw [show k-G*(t*T w 0^2)=(k-G*z)+G*(z-t*T w 0^2) by ring]
    exact dvd_add (by simpa only [B,Nat.cast_pow] using kz) (dvd_mul_of_dvd_right r3 _)
  have eq := f.common bp (by positivity : 0< g*B) wp (dvd_mul_left _ _) wb
  have right := right_mod r1 r2 cd
  have par := pair_parallel f bp gp c co (left_mod dv A _ _ _) right eq
  have v := short_lift pg lm lj lk A
  rw [←mul_assoc] at v
  have ne := r.nonzero pg nz r1 r2 lm lj
    (strict_cost (K:=K) x (by omega) rfl hu)
  exact transfer_nonzero right ne eq
    (y _ ql _ par (cheap_cost x rfl a lg (by positivity) v))

theorem tests_of_cut (f : Fixed n D A E T) (pe : p∣E) (le : ℓ∣E) (h : Frozen b D A T)
    (pb : 0< b) {N : ℕ}
    (a : ∀ B : ℕ, N≤ B → Smooth p ℓ B → Cut D A (T (multipleAt E B)) B) :
    Tests A T E b p ℓ := by
  intro K k
  obtain ⟨L,r⟩ := Support.exclusion f pe le h pb K k
  refine ⟨N+L+1,fun X z w => ?_⟩
  have xp : 0< X := by omega
  have bnd := Nat.le_self_pow (scale_eqs pb).1.ne' X
  have c := a _ (by omega) (w.pow (depth b))
  exact ⟨c.project (by positivity),r X (by omega) w (multipleAt E _) (by unfold multipleAt;positivity)
    (dvd_mul_left _ _) c⟩

#print axioms tests_of_cut

end ThreeCubesResearch.Support
