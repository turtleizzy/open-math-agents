import Dec30AxesFrequent

/-! After cancellation the remaining divisor still tends to infinity. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X P : ℕ} {r : ℤ} {d : Sample}

theorem remove (h : 0< B) (s : (B:ℤ)∣r*(D:ℤ)) (c : 0< r) :
    ∃ q : ℕ, q∣B ∧ (q:ℤ)∣D ∧ (B:ℤ)≤ q*r := by
  have a := Int.natCast_dvd.mp s
  rw [Int.natAbs_mul,←Nat.dvd_gcd_mul_iff_dvd_mul] at a
  let g := B.gcd r.natAbs
  have pos : 0< g := Nat.gcd_pos_of_pos_left _ h
  have l : g≤ r.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr c.ne')
  obtain ⟨q,e⟩ : g∣B := Nat.gcd_dvd_left ..
  change B∣g*D.natAbs at a
  rw [e] at a
  have m : B≤ q*r.natAbs := by rw [e,mul_comm];exact Nat.mul_le_mul_left _ l
  refine ⟨q,by rw [e];exact dvd_mul_left ..,Int.natCast_dvd.mpr
    ((Nat.mul_dvd_mul_iff_left pos).mp a),?_⟩
  have k : (B:ℤ)≤(q:ℤ)*↑r.natAbs := by exact_mod_cast m
  simpa [abs_of_pos c] using k

theorem escape_factor (pb : 0< b) (xp : 0< X) (s : Smooth p ℓ X)
    (w : Twin D A E p ℓ) (a : Recorded A W E P b X d)
    {R : ℤ} (k : (↑(X^(depth b):ℕ):ℤ)∣d.g*R) :
    ∃ q : ℕ, q∣X^(depth b) ∧ Smooth p ℓ q ∧ (q:ℤ)∣R ∧ X≤ q*E := by
  obtain ⟨q,t,c,v⟩ := remove (by positivity) k a.gp
  refine ⟨q,t,piece w.left.prime w.right.prime (s.pow _) t,c,?_⟩
  have u := v.trans (mul_le_mul_of_nonneg_left a.gb (by positivity))
  rw [Nat.cast_pow,←mul_assoc] at u
  have j : cap b+1≤ depth b := by have := scales pb;unfold cap depth;omega
  have y : (X:ℤ)≤(q:ℤ)*E := by
    apply le_of_mul_le_mul_right _ (show 0<(X:ℤ)^(cap b) by positivity)
    rw [←pow_succ']
    exact (pow_le_pow_right₀ (by omega) j).trans u
  exact_mod_cast y

theorem lift_law {L U V z : ℤ} (h : L*d.k=d.g*(U*d.x+V*d.y))
    (a : (B:ℤ)∣d.k-d.g*z) : (B:ℤ)∣d.g*(L*z-(U*d.x+V*d.y)) := by
  obtain ⟨r,k⟩ := a
  exact ⟨-L*r,by linear_combination h-L*k⟩

#print axioms escape_factor
#print axioms lift_law

end ThreeCubesResearch.Axes
