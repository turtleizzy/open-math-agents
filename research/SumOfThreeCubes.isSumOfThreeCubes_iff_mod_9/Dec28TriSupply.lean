import Dec28TriCandidate

/-! Simultaneous local solutions of the single test on arbitrarily large candidate rows. -/
namespace ThreeCubesResearch.ThreeNorms

open ResidualTransfer

theorem candidates {n : ℤ} (ne : n≠0)
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ P M : ℕ, 0<M →
      ∃ (d : ℤ) (r : ℕ), 0<d ∧ P≤r ∧ ∀ m : ℕ, Good (s*n) r m →
        ∃ J : ℤ, ∀ t L : ℤ, 1≤t →
          ∃ Y H : ℤ, L<Y ∧ Y^3-s*n=d*H ∧ FixedPart m J H ∧
            IsCoprime d H ∧ Good (s*n) P (Y^3-s*n) ∧
              ∀ a b c : ℤ, Partition m a b c →
                ∃ X Z : ℤ, Candidate (s*n) Y d H X Z t a b c ∧ X+Z ≡ d [ZMOD M] := by
  obtain ⟨s,hs,g⟩ := simultaneous_pairs ne hn
  refine ⟨s,hs,?_⟩
  intro P M pm
  obtain ⟨d,r,pd,pr,v⟩ := g P M pm
  refine ⟨d,r,pd,pr,?_⟩
  intro m gm
  obtain ⟨J,w⟩ := v m gm
  refine ⟨J,?_⟩
  intro t L ht
  obtain ⟨Y,H,hy,dh,pt,cp,gp,h⟩ := w 0 (20*t) (max L (max 0 (d*(400*t^2*d^2)+s*n)))
    (by omega)
  have yp : 1 ≤ Y := by omega
  have e : Y ≤ Y^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤Y^2 by nlinarith) (show 0≤Y by omega)]
  have more : 400*t^2*d^2 < H := by
    apply lt_of_mul_lt_mul_left _ pd.le
    omega
  have ph : 0 < H := lt_of_le_of_lt (by positivity) more
  refine ⟨Y,H,by omega,dh,pt,cp,gp,?_⟩
  intro a b c p
  obtain ⟨X,Z,i,mark,u⟩ := shares h gm p pt.dvd dh cp 1 1
  have l : Close H d X Z t := ⟨ph,ht,by linarith only [u],more.le⟩
  rcases i.choose l with q|q
  · exact ⟨X,Z,q,mark⟩
  exact ⟨Z,X,q,by rw [add_comm Z];exact mark⟩

#print axioms candidates

end ThreeCubesResearch.ThreeNorms
