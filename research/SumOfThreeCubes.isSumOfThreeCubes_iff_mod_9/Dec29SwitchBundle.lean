import Dec29SwitchBins

/-! A packet of eleven directions, including the divisibility by a shared factor and by the main modulus. -/
namespace ThreeCubesResearch.Switch

structure Bundle (B S T J V W R U : ℤ) where
  d : ℤ
  j : ℕ → ℤ
  g : ℕ → ℤ
  z : ℕ → ℤ
  dp : 0< d
  jp : ∀ i≤10, 0≤ j i
  low : ∀ i≤10, R≤ d*g i
  high : ∀ i≤10, d*g i≤ U
  one : ∀ i≤10, j i≤ J
  two : ∀ i≤10, 0< g i ∧ g i≤ V
  three : ∀ i≤10, |z i|≤ W
  inc : ∀ i l, i< l → l≤10 → j i< j l
  hit : ∀ i≤10, B∣z i-d*g i*(S+T*j i)

variable {E L Y U : ℕ} {B S T W : ℤ} {G : ℕ → ℕ} {z : ℕ → ℤ}

theorem pack (e : 0< E) (y : 1< Y)
    (big : ∀ i< width E L, 0< G i ∧ G i≤ Y^L)
    (small : ∀ i< width E L, ∀ g : ℕ, E.Coprime g → g∣G i → g≤ U)
    (close : ∀ i< width E L, |z i|≤ W ∧ B∣z i-(G i:ℤ)*(S+T*i)) :
    ∃ r : ℕ, Y^r≤ Y^L ∧
      Nonempty (Bundle B S T (width E L) (↑(U*Y^E:ℕ)) W (↑(Y^r:ℕ)) (↑(Y^r*Y:ℕ))) := by
  obtain ⟨j,g,d,r,p,w,v⟩ := bins e y big small
  refine ⟨r,?_,⟨⟨d,fun i => j i,fun i => g i,fun i => z (j i),by positivity,
    fun i _ => by positivity,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · obtain ⟨l,_,_,_,k,_⟩ := w 0 (by decide)
    exact k.trans (big _ l).2
  · intro i l
    obtain ⟨_,h,_,_,k,_⟩ := w i l
    rw [h] at k;exact_mod_cast k
  · intro i l
    obtain ⟨_,h,_,_,_,k⟩ := w i l
    rw [h] at k;exact_mod_cast k
  · intro i l; exact_mod_cast (w i l).1.le
  · intro i l
    obtain ⟨_,_,a,b,_⟩ := w i l
    exact_mod_cast And.intro a b
  · intro i l;exact (close _ (w i l).1).1
  · intro i k a b;exact_mod_cast v i k a b
  · intro i l
    have u := (close _ (w i l).1).2
    rw [(w i l).2.1,Nat.cast_mul] at u
    exact u

#print axioms pack

end ThreeCubesResearch.Switch
