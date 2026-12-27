import Dec27CRWholeResidual

/-! Sign, parity and the residue at nine in the wholly split construction. -/

namespace ThreeCubesResearch.CRSplit.Whole

def Oriented (b : ℤ) : Prop := b%9=0 ∨ b%9=2 ∨ b%9=3 ∨ b%9=8

def Scale (b m h : ℤ) : Prop :=
  (b%3=0 ∧ m=1 ∧ h=1) ∨ (b%3=2 ∧ m=27 ∧ h=9)

variable {n b m h z x : ℤ}

theorem orient (n : ℤ) : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
    ((s*n)%3=0 ∨ (s*n)%3=2) ∧ (n%9≠4 → n%9≠5 → Oriented (s*n)) := by
  by_cases h : n%9=0 ∨ n%9=2 ∨ n%9=3 ∨ n%9=5 ∨ n%9=8
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [one_mul]
    unfold Oriented
    omega
  refine ⟨-1,Or.inr rfl,?_⟩
  rw [neg_one_mul]
  unfold Oriented
  omega

theorem scaling (e : b%3=0 ∨ b%3=2) : ∃ m h, Scale b m h := by
  rcases e with e|e
  · exact ⟨1,1,Or.inl ⟨e,rfl,rfl⟩⟩
  · exact ⟨27,9,Or.inr ⟨e,rfl,rfl⟩⟩

theorem Scale.base (s : Scale b m h) (ne : b≠0) : Base m b := by
  rcases s with ⟨_,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · exact ⟨by decide,ne,⟨1,0,by ring⟩,by unfold Int.ModEq;norm_num;omega⟩
  have cp : IsCoprime (3:ℤ) b := by
    obtain ⟨j,hj⟩ : (3:ℤ)∣b+1 := by omega
    exact ⟨j,-1,by linear_combination -hj⟩
  exact ⟨by decide,ne,by simpa using cp.pow_left (m:=3),by unfold Int.ModEq;norm_num;omega⟩

theorem Scale.factor (s : Scale b m h) (z : ℤ) :
    (h*z)^3-b=m^2*z^3-b := by
  rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> ring

theorem Scale.pos (s : Scale b m h) : 1≤h := by
  rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> decide

theorem Scale.nine (s : Scale b m h) (o : Oriented b) (e : z%3=1) :
    ((h*z)^3-b)%9=1 ∨ ((h*z)^3-b)%9=7 := by
  unfold Oriented at o
  rcases s with ⟨l,rfl,rfl⟩|⟨l,rfl,rfl⟩
  · obtain ⟨w,hw⟩ : (3:ℤ)∣z-1 := by omega
    have hd : (9:ℤ)∣z^3-1 := by
      refine ⟨w*(1+3*w+3*w^2),?_⟩
      linear_combination (z^2+z*(1+3*w)+(1+3*w)^2)*hw
    rw [one_mul]
    omega
  · rw [mul_pow]
    norm_num
    omega

theorem parity (e : (x^3-b)%2=1) : x%2=1-b%2 := by
  have h : x^3 ≡ x [ZMOD 2] := by
    have q : x ≡ 0 [ZMOD 2] ∨ x ≡ 1 [ZMOD 2] := by unfold Int.ModEq;omega
    rcases q with h|h
    · simpa using (h.pow 3).trans (show (0:ℤ)^3 ≡ x [ZMOD 2] by simpa using h.symm)
    · simpa using (h.pow 3).trans (show (1:ℤ)^3 ≡ x [ZMOD 2] by simpa using h.symm)
  unfold Int.ModEq at h
  omega

theorem Scale.output (s : Scale b m h) (ne : b≠0) (M : ℕ) (L : ℤ) :
    ∃ x : ℤ, L<x ∧ x%2=1-b%2 ∧
      (Oriented b → (x^3-b)%9=1 ∨ (x^3-b)%9=7) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣x^3-b → p>M ∧ p%3=1 := by
  obtain ⟨z,hz,e,e₂,hp⟩ := (s.base ne).split_unbounded M (max L 0)
  refine ⟨h*z,?_,parity (by rw [s.factor];exact e₂),fun o => s.nine o e,?_⟩
  · have hL : L<z := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr s.pos) (show 0≤z by omega)]
  · rwa [s.factor]

#print axioms orient
#print axioms Scale.output

end ThreeCubesResearch.CRSplit.Whole
