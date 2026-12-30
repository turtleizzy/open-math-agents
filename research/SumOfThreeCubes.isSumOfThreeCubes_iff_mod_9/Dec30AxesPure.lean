import Dec30AxesQuotient

/-! A pure power in the uncanceled factor carries the exact linear congruence. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P X Y : ℕ} {L U V : ℤ}

/-- A primitive vector, now with no scalar loss on its mark. -/
def Exact (A W : Vec) (B : ℕ) (L U V : ℤ) :=
  ∃ d : Sample, ∃ z : ℤ, IsCoprime d.x d.y ∧ Tag A W B (bare d z) ∧
    (B:ℤ)∣L*z-(U*d.x+V*d.y)

theorem pure (f : Fixed n D A E T) (w : Twin D A E p ℓ) (pb : 0< b)
    (a : Frequent A T E b p ℓ P L U V) (N : ℕ) :
    ∃ Y : ℕ, N< Y ∧ Smooth p ℓ Y ∧ Exact A (atPower T E b Y) (Y^(depth b)) L U V := by
  let e := N*depth b
  let m := p^e*ℓ^e
  obtain ⟨X,k,h,d,v,r⟩ := a (m*E+1)
  have xp : 0< X := by omega
  obtain ⟨z,mk,o⟩ := v.tag.lift
  obtain ⟨q,s,t,j,u⟩ := escape_factor pb xp h w v (lift_law r o)
  have l : m< q := by
    by_contra! g
    exact (Nat.not_succ_le_self _) (k.trans (u.trans (Nat.mul_le_mul_right E g)))
  have aux (r : ℕ) (hp : r.Prime) (c : Smooth p ℓ (r^N)) (g : r^e∣q) :
      ∃ Y : ℕ, N< Y ∧ Smooth p ℓ Y ∧ Exact A (atPower T E b Y) (Y^(depth b)) L U V := by
    have big : N< r^N := Nat.lt_pow_self hp.one_lt
    have bq : (r^N)^(depth b)∣q := by rw [←pow_mul];exact g
    have yx := bq.trans s
    have delta := (Nat.pow_dvd_pow_iff (scale_eqs pb).1.ne').mp yx
    exact ⟨r^N,big,c,d,z,v.primitive,(bare_tag (d:=d) v.tag.lat mk).lower yx
      (at_common f ((Nat.zero_le _).trans_lt big) xp delta),(Int.natCast_dvd_natCast.mpr bq).trans j⟩
  rcases side_of_large w.left.prime.pos w.right.prime.pos t l with x|x
  · exact aux p w.left.prime ⟨N,0,by simp⟩ x
  · exact aux ℓ w.right.prime ⟨0,N,by simp⟩ x

#print axioms pure

end ThreeCubesResearch.Axes
