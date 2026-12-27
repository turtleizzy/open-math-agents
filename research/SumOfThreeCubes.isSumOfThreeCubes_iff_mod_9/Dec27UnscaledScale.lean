import Dec27UnscaledWild

/-! The coefficient q in a total q w. For 9 ∣ n one needs to allow q=n/3. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

structure Scale (n d q c : ℤ) : Prop where
  eq : n = d*q
  sq : q^2 = d*c
  cases : d=1 ∨ (d=3 ∧ 3∣c)

variable {n s q d c w : ℤ}

theorem three (hn : ¬ 3∣n) : IsCoprime 3 n := by
  rw [Int.isCoprime_iff_nat_coprime,show (3 : ℤ).natAbs = 3 by rfl,
    Nat.prime_three.coprime_iff_not_dvd]
  exact fun h => hn (Int.natAbs_dvd_natAbs.mp h)

private theorem scale1 (hs : s ≡ n [ZMOD 3]) (hn : ¬ 9∣n) (k : ℕ) :
    ∃ w : ℤ, n*w ≡ s [ZMOD 3^k] := by
  by_cases h : 3∣n
  · obtain ⟨b,hb⟩ := h
    have hb' : ¬3∣b := by omega
    obtain ⟨a,ha⟩ : 3 ∣ s := hs.dvd_iff.mpr ⟨b,hb⟩
    obtain ⟨i,hi⟩ := inverse_mod (show IsCoprime (3^k) b from (three hb').pow_left)
    refine ⟨i*a,?_⟩
    rw [hb,ha, mul_assoc,←mul_assoc b]
    simpa using (hi.mul_right a).mul_left 3
  obtain ⟨i,hi⟩ := inverse_mod (show IsCoprime (3^k) n from (three h).pow_left)
  exact ⟨i*s,by simpa [mul_assoc] using hi.mul_right s⟩

private theorem scale3 (hs : 3 ∣ s) (k : ℕ)
    (e : s^3+6*s ≡ 3*q [ZMOD 3^(k+1)]) :
    ∃ w : ℤ, q*w ≡ s [ZMOD 3^k] := by
  obtain ⟨z,hz⟩ := hs
  have h : (3*z^2+2)*s ≡ q [ZMOD 3^k] := by
    apply Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0)
    rw [←pow_succ',show 3*((3*z^2+2)*s)=s^3+6*s by rw [hz];ring]
    exact e
  have co : IsCoprime 3 (3*z^2+2) := ⟨z^2+1,-1,by ring⟩
  obtain ⟨i,hi⟩ := inverse_mod (show IsCoprime (3^k) (3*z^2+2) from co.pow_left)
  refine ⟨i,(h.symm.mul_right i).trans ?_⟩
  rw [mul_right_comm]
  simpa using hi.mul_right s

theorem scaled (h4 : n%9≠4) (h5 : n%9≠5) (k : ℕ) :
    ∃ d q c w x y : ℤ, Scale n d q c ∧ sign x ∧ sign y ∧
      3∣q*(w-d) ∧ val (q*w) x y ≡ n [ZMOD 3^k] := by
  obtain ⟨s,x,y,hx,hy,h9,hs,e⟩ := at_three h4 h5 (k+1)
  have ek := e.of_dvd (pow_dvd_pow _ (Nat.le_succ k))
  by_cases h : 9∣n
  · obtain ⟨m,hm⟩ := h
    have sm : 3∣s := hs.dvd_iff.mpr (by omega)
    have g : s^3+6*s ≡ 3*(3*m) [ZMOD 3^(k+1)] := by
      rw [show 3*(3*m)=n by omega]
      have j := h9 ⟨m,hm⟩
      rw [show s^3+6*s=val s x y by
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
          first | omega | unfold val; ring]
      exact e
    obtain ⟨w,hw⟩ := scale3 sm k g
    have sc : Scale n 3 (3*m) (3*m^2) :=
      ⟨by omega,by ring,Or.inr ⟨rfl,dvd_mul_right _ _⟩⟩
    refine ⟨3,3*m,3*m^2,w,x,y,sc,hx,hy,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_⟩
    exact (val_congr hw (Int.ModEq.refl _) (Int.ModEq.refl _)).trans ek
  obtain ⟨w,hw⟩ := scale1 hs h (k+1)
  have g := (hw.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero k))).trans hs
  refine ⟨1,n,n^2,w,x,y,⟨by ring,by ring,Or.inl rfl⟩,hx,hy,?_,?_⟩
  · rw [mul_sub,mul_one]; exact g.symm.dvd
  exact (val_congr (hw.of_dvd (pow_dvd_pow _ (Nat.le_succ k))) (Int.ModEq.refl _)
    (Int.ModEq.refl _)).trans ek

#print axioms scaled
end ThreeCubesResearch.Unscaled
