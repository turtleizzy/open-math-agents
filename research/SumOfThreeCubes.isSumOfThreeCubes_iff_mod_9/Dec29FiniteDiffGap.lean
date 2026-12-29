import Dec29FiniteDiffOrder
import Mathlib.Algebra.Order.Ring.Abs

/-! How far a finite list of square roots must spread in an integer interval. -/
namespace ThreeCubesResearch.FiniteDiff

variable {d l : ℕ} {G : ℤ}

theorem diff_bound (f : ℕ → ℤ) (d i : ℕ)
    (h : ∀ j ≤ i+d, |f j| < G) :
    |diff d f i| < 2^d*G := by
  induction d generalizing i with
  | zero => simpa only [diff,pow_zero,one_mul] using h i (by omega)
  | succ d ih =>
    have h₁ := ih (i+1) (fun j hj => h j (by omega))
    have h₂ := ih i (fun j hj => h j (by omega))
    rw [diff,inc,pow_succ']
    exact lt_of_le_of_lt (abs_sub _ _) ((add_lt_add h₁ h₂).trans_eq (by ring))

lemma diff_cast (n d i : ℕ) (f : ℕ → ℤ) :
    ((diff d f i:ℤ) : ZMod n) = diff d (fun j => (f j:ZMod n)) i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [diff,inc,Int.cast_sub,ih]

lemma dvd_back {s m : ℤ} {N : ℕ} [NeZero N] (hs : s ∣ (N:ℤ)) (h : (s:ZMod N) ∣ (m:ZMod N)) :
    s ∣ m := by
  obtain ⟨u,hu⟩ := h
  have hv : (N:ℤ) ∣ m-s*u.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    rw [ZMod.natCast_zmod_val,hu,sub_self]
  exact (dvd_sub_left (dvd_mul_right s (u.val:ℤ))).mp (hs.trans hv)

abbrev Mod (l d : ℕ) := ZMod (3^(l*(d+1)))

theorem diff_gap (hd : 2*d < l) {f : ℕ → Mod l d} {A B C : Mod l d}
    (ha : IsUnit A) (hc : IsUnit C)
    (e : ∀ i : ℕ, A*(f i)^2 = B + 3^l*C*i)
    (h : ∀ i, IsUnit (A*(f (i+1)+f i))) (hf : ∀ i, IsUnit (f i))
    (u : ℕ → ℤ) (hu : ∀ i, (u i:Mod l d)=2*f i) :
    (3:ℤ)^(l*d) ≤ |diff d u 0| := by
  have h2 : IsUnit (2 : Mod l d) := by
    simpa using unit_cast 2 (by decide) (l*(d+1))
  have he : ((diff d u 0:ℤ):Mod l d) = 2*diff d f 0 := by
    rw [diff_cast,show (fun i => (u i:Mod l d)) = (fun i => 2*f i) from funext hu,
      diff_mul]
  have hdv : (3:ℤ)^(l*d) ∣ diff d u 0 := by
    apply dvd_back (N:=3^(l*(d+1)))
    · push_cast
      exact pow_dvd_pow _ (by rw [Nat.mul_add]; omega)
    push_cast
    rw [he,pow_mul (3:Mod l d) l d]
    exact dvd_mul_of_dvd_right (smooth_root e h d d le_rfl 0) _
  have hne : diff d u 0 ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    have h0 : diff d f 0 = 0 := h2.mul_left_cancel (by rw [←he,mul_zero])
    obtain ⟨a,b,z,_,ub,hl⟩ := leading e h hf ha hc h2 d
    have hp : ((3:Mod l d)^l)^(d+1) = 0 := by
      rw [←pow_mul]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^(l*(d+1)))
    rw [h0,mul_zero,hp,zero_mul,add_zero,mul_assoc] at hl
    exact coeff hd (ub.mul_left_cancel (by rw [←hl,mul_zero]))
  apply Int.le_of_dvd (abs_pos.mpr hne)
  rcases le_total 0 (diff d u 0) with hn|hn
  · rwa [abs_of_nonneg hn]
  rwa [abs_of_nonpos hn,dvd_neg]

#print axioms diff_gap

end ThreeCubesResearch.FiniteDiff
