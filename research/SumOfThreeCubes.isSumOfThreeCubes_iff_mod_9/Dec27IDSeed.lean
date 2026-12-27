import Dec27IDScale

/-! Reduction of the sextic section to eleven residual classes at three. -/
namespace ThreeCubesResearch.ID.Sextic.Scale
open GUCone.Approx

def Seed (a v r : ℤ) : Prop :=
  (r = 3 ∨ r = 9) ∧ ¬ 3 ∣ v ∧ 3 ∣ a + 2 - (v+1)^3 ∧
  ∀ j : Fin 27, level v (j.val : ℤ) ≡ a [ZMOD 27] →
    (3*r ∣ X v (j.val : ℤ)) ∧ (3*r ∣ Y v (j.val : ℤ)) ∧
    (3*r ∣ Z v (j.val : ℤ)) ∧ (r ∣ den v (j.val : ℤ)) ∧ ¬ (3*r ∣ den v (j.val : ℤ))

theorem signedSeed (n : ℤ) (h4 : n%9 ≠ 4) (h5 : n%9 ≠ 5) :
    ∃ s a v r : ℤ, (s=1 ∨ s = -1) ∧ s*n ≡ a [ZMOD 27] ∧ Seed a v r := by
  have h :
    (n ≡ 0 [ZMOD 27] ∨ -n ≡ 0 [ZMOD 27]) ∨
    (n ≡ 1 [ZMOD 27] ∨ -n ≡ 1 [ZMOD 27]) ∨
    (n ≡ 3 [ZMOD 27] ∨ -n ≡ 3 [ZMOD 27]) ∨
    (n ≡ 7 [ZMOD 27] ∨ -n ≡ 7 [ZMOD 27]) ∨
    (n ≡ 10 [ZMOD 27] ∨ -n ≡ 10 [ZMOD 27]) ∨
    (n ≡ 12 [ZMOD 27] ∨ -n ≡ 12 [ZMOD 27]) ∨
    (n ≡ 16 [ZMOD 27] ∨ -n ≡ 16 [ZMOD 27]) ∨
    (n ≡ 18 [ZMOD 27] ∨ -n ≡ 18 [ZMOD 27]) ∨
    (n ≡ 19 [ZMOD 27] ∨ -n ≡ 19 [ZMOD 27]) ∨
    (n ≡ 21 [ZMOD 27] ∨ -n ≡ 21 [ZMOD 27]) ∨
    (n ≡ 25 [ZMOD 27] ∨ -n ≡ 25 [ZMOD 27]) := by
    unfold Int.ModEq
    omega
  have lift (a v r : ℤ) (hz : n ≡ a [ZMOD 27] ∨ -n ≡ a [ZMOD 27]) (hs : Seed a v r) :
      ∃ s a v r : ℤ, (s=1 ∨ s = -1) ∧ s*n ≡ a [ZMOD 27] ∧ Seed a v r := by
    rcases hz with hp|hn
    · exact ⟨1,a,v,r,Or.inl rfl,by simpa only [one_mul] using hp,hs⟩
    · exact ⟨-1,a,v,r,Or.inr rfl,by simpa only [neg_mul,one_mul] using hn,hs⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact lift 0 (-2) 9 h (by unfold Seed; decide +kernel)
  · exact lift 1 (-1) 3 h (by unfold Seed; decide +kernel)
  · exact lift 3 (-2) 9 h (by unfold Seed; decide +kernel)
  · exact lift 7 (-1) 3 h (by unfold Seed; decide +kernel)
  · exact lift 10 2 3 h (by unfold Seed; decide +kernel)
  · exact lift 12 1 9 h (by unfold Seed; decide +kernel)
  · exact lift 16 (-1) 3 h (by unfold Seed; decide +kernel)
  · exact lift 18 (-2) 9 h (by unfold Seed; decide +kernel)
  · exact lift 19 (-1) 3 h (by unfold Seed; decide +kernel)
  · exact lift 21 4 9 h (by unfold Seed; decide +kernel)
  · exact lift 25 (-1) 3 h (by unfold Seed; decide +kernel)

variable {a v r e w k : ℤ}

theorem coprime_three (hv : ¬ 3 ∣ v) : IsCoprime 3 v := by
  rw [Int.isCoprime_iff_nat_coprime,show (3 : ℤ).natAbs = 3 by rfl,
    Nat.prime_three.coprime_iff_not_dvd]
  exact fun h => hv (Int.natAbs_dvd_natAbs.mp h)

theorem coprime_two (hv : ¬ 2 ∣ v) : IsCoprime 2 v := by
  rw [Int.isCoprime_iff_nat_coprime,show (2 : ℤ).natAbs = 2 by rfl,
    Nat.prime_two.coprime_iff_not_dvd]
  exact fun h => hv (Int.natAbs_dvd_natAbs.mp h)

theorem Seed.unit (hs : Seed a v r) : IsCoprime 27 v := by
  rw [show (27:ℤ) = 3^3 by decide]
  exact (coprime_three hs.2.1).pow_left


private theorem specialize_pair (e w h : ℤ) :
    B e w (w*h) = w^5 * Y (e*w) h ∧ C e w (w*h) = w^5 * Z (e*w) h := by
  obtain ⟨hm,hr,_,hp⟩ := specialize e w h
  unfold B C Y Z
  rw [hm,hr,hp]
  constructor <;> ring

set_option maxHeartbeats 1400000 in
private theorem normalize (h : ℤ) (hv : e*w ≡ v [ZMOD 27]) (hk : k ≡ w*h [ZMOD 27]) :
    M e w k ≡ level v h [ZMOD 27] ∧
    P e w k ≡ w^5 * X v h [ZMOD 27] ∧
    B e w k ≡ w^5 * Y v h [ZMOD 27] ∧
    C e w k ≡ w^5 * Z v h [ZMOD 27] ∧
    E e w k ≡ w^3 * den v h [ZMOD 27] := by
  obtain ⟨hm,_,he,hp⟩ := specialize e w h
  obtain ⟨hb,hc⟩ := specialize_pair e w h
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≡ M e w (w*h) [ZMOD 27] := by unfold M; gcongr
      _ ≡ _ [ZMOD 27] := by rw [hm]; unfold level; gcongr
  · calc
      _ ≡ P e w (w*h) [ZMOD 27] := by simp only [P,Q,L,R,H]; gcongr
      _ ≡ _ [ZMOD 27] := by rw [hp]; simp only [X,ratio]; gcongr
  · calc
      _ ≡ B e w (w*h) [ZMOD 27] := by simp only [B,M,P,Q,L,R,H]; gcongr
      _ ≡ _ [ZMOD 27] := by rw [hb]; simp only [Y,level,X,ratio]; gcongr
  · calc
      _ ≡ C e w (w*h) [ZMOD 27] := by simp only [C,M,R,H]; gcongr
      _ ≡ _ [ZMOD 27] := by rw [hc]; simp only [Z,level,ratio]; gcongr
  · calc
      _ ≡ E e w (w*h) [ZMOD 27] := by simp only [E,R,H]; gcongr
      _ ≡ _ [ZMOD 27] := by rw [he]; simp only [den,ratio]; gcongr

theorem Seed.three (hs : Seed a v r) (hv : e*w ≡ v [ZMOD 27])
    (ha : M e w k ≡ a [ZMOD 27]) :
    3*r ∣ P e w k ∧ 3*r ∣ B e w k ∧ 3*r ∣ C e w k ∧
      3*r ∣ F e w k ∧ ¬ 3*r*3 ∣ F e w k := by
  have hw : IsCoprime 27 w :=
    (coprime_mod hv hs.unit).of_isCoprime_of_dvd_right (dvd_mul_left w e)
  obtain ⟨i,hi⟩ := inverse_mod hw
  let j : Fin 27 := ⟨(i*k%27).toNat,by omega⟩
  have hj : (j.val:ℤ) ≡ i*k [ZMOD 27] := by
    have e : (j.val:ℤ) = i*k%27 := by unfold j; simp; omega
    rw [e]
    exact Int.mod_modEq _ _
  have hk : k ≡ w*(j.val:ℤ) [ZMOD 27] := by
    calc
      _ ≡ w*i*k [ZMOD 27] := by simpa only [one_mul] using (hi.mul_right k).symm
      _ ≡ _ [ZMOD 27] := by rw [mul_assoc]; exact hj.symm.mul_left w
  obtain ⟨hm,hp,hb,hc,he⟩ := normalize _ hv hk
  obtain ⟨hx,hy,hz,hd,hn⟩ := hs.2.2.2 j (hm.symm.trans ha)
  have hr : 3*r ∣ 27 := by rcases hs.1 with h|h <;> rw [h] <;> decide
  have hr' : r ∣ 27 := dvd_trans (dvd_mul_left r 3) hr
  refine ⟨(hp.of_dvd hr).dvd_iff.mpr (dvd_mul_of_dvd_right hx _),
    (hb.of_dvd hr).dvd_iff.mpr (dvd_mul_of_dvd_right hy _),
    (hc.of_dvd hr).dvd_iff.mpr (dvd_mul_of_dvd_right hz _),?_,?_⟩
  · have hd' := (he.of_dvd hr').dvd_iff.mpr (dvd_mul_of_dvd_right hd _)
    unfold F
    rw [mul_assoc]
    exact mul_dvd_mul_left 3 (dvd_mul_of_dvd_right hd' _)
  · intro hf
    unfold F at hf
    rw [mul_assoc,mul_assoc] at hf
    have hv' : 3*r ∣ w^2 * E e w k := by
      rw [mul_comm 3 r]
      exact (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hf
    have hu := hw.of_isCoprime_of_dvd_left hr
    have hw' := hu.pow_right.dvd_of_dvd_mul_left hv'
    exact hn (hu.pow_right.dvd_of_dvd_mul_left ((he.of_dvd hr).dvd_iff.mp hw'))

#print axioms signedSeed
#print axioms Seed.three

end ThreeCubesResearch.ID.Sextic.Scale
