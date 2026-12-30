import Dec30NXUAdic

/-! Integer congruence witnesses at every modulus with the first two summands adding exactly to u. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

def Mod (u : ℤ) (m : ℕ) : Prop := ∃ b d : ℤ, (m:ℤ)∣F u b d

variable {m n p : ℕ} {u : ℤ}

theorem mod_prime [Fact p.Prime] (i : At p u) (j : ℕ) : Mod u (p^j) := by
  obtain ⟨b,d,e⟩ := i
  let f : ℤ_[p] →+* ZMod (p^j) := PadicInt.toZModPow j
  refine ⟨(f b).val,(f d).val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  unfold F at e ⊢
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simpa using congrArg f e

theorem Mod.merge (i : Mod u m) (j : Mod u n) (c : m.Coprime n) : Mod u (m*n) := by
  obtain ⟨b,d,l⟩ := i
  obtain ⟨a,r,t⟩ := j
  have cp : IsCoprime (m:ℤ) n := Int.isCoprime_iff_nat_coprime.mpr (by simpa using c)
  have k (b a : ℤ) : ∃ z : ℤ, b ≡ z [ZMOD m] ∧ a ≡ z [ZMOD n] := by
    obtain ⟨s,w,v⟩ := cp
    exact ⟨b*w*n+a*s*m,Int.modEq_iff_dvd.mpr ⟨s*(a-b),by linear_combination b*v⟩,
      Int.modEq_iff_dvd.mpr ⟨w*(b-a),by linear_combination a*v⟩⟩
  obtain ⟨x,f,g⟩ := k b a
  obtain ⟨y,o,q⟩ := k d r
  have step {h z v : ℤ} (p : z ≡ x [ZMOD h]) (s : v ≡ y [ZMOD h])
      (e : h∣F u z v) : h∣F u x y := by
    rw [←Int.modEq_zero_iff_dvd] at e ⊢
    exact (show F u z v ≡ F u x y [ZMOD h] from
      (((((p.add_right u).mul p).sub_right 1).mul_left u).sub (s.pow 3))).symm.trans e
  exact ⟨x,y,by rw [Nat.cast_mul];exact cp.mul_dvd (step f o l) (step g q t)⟩

theorem modular (h : ¬2∣u) : ∀ m : ℕ, m≠0 →
    ∃ x y z : ℤ, x+y=u ∧ (m:ℤ)∣x^3+y^3+z^3-target u := by
  have k : ∀ m : ℕ, m≠0 → Mod u m := by
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
    · intro p j hp _ _
      let : Fact p.Prime := ⟨hp⟩
      exact mod_prime (at_all h) j
    · exact fun q => (q rfl).elim
    · exact fun _ => ⟨0,0,by simp⟩
    intro a b v w c i j _
    exact (i (by omega)).merge (j (by omega)) c
  intro m t
  obtain ⟨b,d,z⟩ := k m t
  exact ⟨3*b+2*u,-3*b-u,-3*d,by ring,by
    unfold target
    rw [transfer]
    exact dvd_mul_of_dvd_right z _⟩

#print axioms modular
end Tangent

end ThreeCubesResearch.NX
