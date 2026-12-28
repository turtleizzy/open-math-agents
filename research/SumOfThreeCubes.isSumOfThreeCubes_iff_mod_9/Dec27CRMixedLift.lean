import Dec27CRMixedPlan

/-! At the ramified primes a rescaled cubic reduces to a unit times its input. -/
namespace ThreeCubesResearch.CRMixed

variable {p : ℕ} {a d c b n : ℤ}

theorem series (hp : p.Prime) (ha : (p:ℤ)∣a) (hd : (p:ℤ)∣d) (hc : ¬(p:ℤ)∣c)
    (n : ℤ) (k : ℕ) : ∃ x : ℤ, a*x^3+d*x^2+c*x ≡ n [ZMOD (p:ℤ)^k] := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,eq⟩ := CRSplit.cp_cast hp (CRSplit.cast_ne hc)
  have seed : (p:ℤ)∣a*(v*n)^3+d*(v*n)^2+c*(v*n)-n := by
    rw [show a*(v*n)^3+d*(v*n)^2+c*(v*n)-n=a*(v*n)^3+d*(v*n)^2+p*(-u*n) by
      linear_combination n*eq]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hd _))
      (dvd_mul_right _ _)
  obtain ⟨x,_,hx⟩ := CRSplit.lift_root (fun x => a*x^3+d*x^2+c*x-n)
    (fun x => 3*a*x^2+2*d*x+c) (fun x y => ⟨a*(3*x+y)+d,by ring⟩) seed (by
      intro x _
      apply CRSplit.cp_cast hp
      push_cast
      simpa [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd] using CRSplit.cast_ne hc) k
  exact ⟨x,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega)) hx))⟩

theorem Plan.level_at (h : Plan n b) (hp : p.Prime) (gt : 5≤p)
    (dv : (p:ℤ)∣n) (k : ℕ) : At b n p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e : (b:ZMod p)=1 := by simpa using
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr (h.level p hp gt dv)
  obtain ⟨h2,h3⟩ := CRSplit.prime_two_three hp (by omega)
  have zero : (B b:ZMod p)=0 := by
    have g := congrArg (fun z : ℤ => (z:ZMod p)) (four h.odd)
    push_cast at g
    rw [e,one_pow,sub_self,show (4:ZMod p)=2*2 by ring] at g
    exact (mul_eq_zero.mp g).resolve_left (mul_ne_zero h2 h2)
  have seed : (p:ℤ)∣F b 0 1-n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp [F,zero,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv]
  obtain ⟨m,_,hm⟩ := CRSplit.lift_root (fun x => F b x 1-n) (fun x => 3*x^2+6*b^4)
    (fun x y => ⟨3*x+y,by unfold F;ring⟩) seed (by
      intro x hx
      apply CRSplit.cp_cast hp
      have ex : (x:ZMod p)=0 := by simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hx
      push_cast
      simpa [ex,e,show (6:ZMod p)=2*3 by ring] using mul_ne_zero h2 h3) k
  exact ⟨m,1,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega)) hm)),
    fun _ d => (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one d)⟩

#print axioms series
#print axioms Plan.level_at
end ThreeCubesResearch.CRMixed
