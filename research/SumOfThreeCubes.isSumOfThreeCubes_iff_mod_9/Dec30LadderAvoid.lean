import Dec29SwitchLift
import Dec30LadderScale
import Dec30LadderPin

/-! The two modulus tests at the variable cutoff. -/
namespace ThreeCubesResearch.Ladder

open Switch Stride Seven FX.Mesh RootBarrier Block

variable {b : ℕ} {A W v : Vec} {X E g B d u : ℕ} {K : ℤ}

def Unavailable (b : ℕ) (A W : Vec) (E X : ℕ) (K : ℤ) :=
  ∀ {m j z : ℤ}, (m≠0 ∨ j≠0) → Mark A W (X^(depth b)) m j z →
    ∀ {u d g : ℕ} {G k : ℤ}, u<(depth b) → (10*b)*u≤(6*b+1)*(d+(depth b)) →
      E.Coprime g → X^d≤ g → (g:ℤ)∣G → 0< G → (X:ℤ)^(depth b)∣k-G*z →
      G*|m|≤ K*(X:ℤ)^u → G*|j|≤ K*(X:ℤ)^u → |k|≤ K*(X:ℤ)^u → False

theorem cheap_cost (x : 0< X) (e : B=X^(depth b)) (a : (10*b)*u≤(6*b+1)*(d+(depth b)))
    (p : X^d≤ g) (nn : 0≤ K) (bound : sz v≤ K*(X:ℤ)^u) :
    sz v^(10*b)≤ K^(10*b)*(↑(g*B:ℕ):ℤ)^(6*b+1) := by
  have xx : 1≤(X:ℤ) := by omega
  have gg : (X:ℤ)^(d+(depth b))≤ ↑(g*B:ℕ) := by
    rw [pow_add,e]
    exact_mod_cast Nat.mul_le_mul_right (X^(depth b)) p
  apply (pow_le_pow_left₀ (sz_nonneg _) bound (10*b)).trans
  rw [mul_pow,←pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (10*b),mul_comm (6*b+1)] at a
  apply (pow_le_pow_right₀ xx a).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) gg _

theorem strict_cost (x : 0< X) (s : |coeff A 0|^2*K<(X:ℤ)) (e : B=X^(depth b))
    (hu : u<(depth b)) : |coeff A 0|^2*(K*(X:ℤ)^u)<(B:ℤ) := by
  rw [e,Nat.cast_pow,←mul_assoc]
  apply (mul_lt_mul_of_pos_right s (by positivity : 0<(X:ℤ)^u)).trans_le
  rw [←pow_succ']
  exact pow_le_pow_right₀ (by omega) hu

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec} {E p : ℕ}

theorem exclusion (f : Fixed n D A E T) (bad : Bad D A E p) (h : Frozen b D A T) (pb : 0< b)
    (K : ℤ) (kn : 0≤ K) : ∃ N : ℕ, ∀ X : ℕ, N≤ X → ∀ e : ℕ, X^(depth b)=p^e →
      ∀ w : ℕ, 0< w → X^(depth b)∣w → Contact n D A (T w) (X^(depth b)) → Unavailable b A (T w) E X K := by
  have wn := weight_nn A
  obtain ⟨L,y⟩ := h ((weight A*K)^(10*b)) (by positivity)
  refine ⟨L+(|coeff A 0|^2*K).natAbs+1,?_⟩
  intro X xl e be w wp wb r m j z nz mark u d g G k hu a c lg dv pg kz lm lj lk
  let B := X^(depth b)
  have x : 0< X := by omega
  have bp : 0< B := pow_pos x _
  have gp : 0< g := (pow_pos x d).trans_le lg
  have small : X≤ X^(depth b) :=
    (pow_one X).symm.le.trans (pow_le_pow_right₀ (by omega) (scale_eqs pb).1)
  have ql : L≤ g*B := (show L≤ X by omega).trans (small.trans (Nat.le_mul_of_pos_left B gp))
  have co : IsCoprime (g:ℤ) (B:ℤ) := by
    symm
    apply bad.localCoprime be
    rw [Int.natCast_dvd,Int.natAbs_natCast]
    exact (bad.prime.coprime_iff_not_dvd.mp (c.of_dvd_left bad.pe))
  obtain ⟨t,r1,r2,r3⟩ := mark
  have cd : (B:ℤ)∣k-G*(t*T w 0^2) := by
    rw [show k-G*(t*T w 0^2)=(k-G*z)+G*(z-t*T w 0^2) by ring]
    exact dvd_add (by simpa only [B,Nat.cast_pow] using kz) (dvd_mul_of_dvd_right r3 _)
  have eq := f.common bp (by positivity : 0< g*B) wp (dvd_mul_left _ _) wb
  have right := right_mod r1 r2 cd
  have par := pair_parallel f bp gp c co (left_mod dv A _ _ _) right eq
  have v := short_lift pg lm lj lk A
  rw [←mul_assoc] at v
  have ne := marked_nonzero r pg nz r1 r2 lm lj
    (strict_cost (K:=K) x (by omega) rfl hu)
  exact transfer_nonzero right ne eq
    (y _ ql _ par (cheap_cost x rfl a lg (by positivity) v))

#print axioms exclusion

end ThreeCubesResearch.Ladder
