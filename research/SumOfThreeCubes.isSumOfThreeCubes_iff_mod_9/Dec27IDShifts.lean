import Dec27IDSource

/-! Build a long list of distinct residues such that every forward
difference gives a translation of a single root to another root. No
distribution theorem for roots of cubics modulo primes is needed. -/

namespace ThreeCubesResearch.ID
variable {n L H b : ℤ} {J : ℕ → ℤ} {k : ℕ}

structure RootShifts (n L H b : ℤ) (J : ℕ → ℤ) (k : ℕ) : Prop where
  pos : 0 < H
  unit : H ≡ 1 [ZMOD L]
  zero : J 0 = 0
  pair : ∀ i j : ℕ, j ≤ i → i ≤ k → (b+J i-J j)^3 ≡ n [ZMOD H]
  diff : ∀ i j : ℕ, j < i → i ≤ k → ¬J i ≡ J j [ZMOD H]

private theorem next_roots (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) :
    ∃ M u d : ℤ, 0 < M ∧ M ≡ 1 [ZMOD L] ∧ M ≡ 1 [ZMOD H] ∧
      u ≡ 0 [ZMOD H] ∧ d ≡ 0 [ZMOD H] ∧ ¬d ≡ 0 [ZMOD M] ∧
      u^3 ≡ n [ZMOD M] ∧ (u+d)^3 ≡ n [ZMOD M] := by
  let t := H*L
  let M := 1728*n^4*t^6+1
  let u := -3*n*t-72*n^3*t^4
  let d := 6*n*t
  have ht : 0 < t := by unfold t;positivity
  have hM : 0 < M := by unfold M;positivity
  have hd : 0 < d := by unfold d;positivity
  have hd' : d < M := by
    have h1 : 1 ≤ n^3*t^5 := by
      have : 0<n^3*t^5 := by positivity
      omega
    have h2 := mul_le_mul_of_nonneg_right h1 hd.le
    unfold M
    unfold d at *
    nlinarith only [h2,hd]
  refine ⟨M,u,d,hM,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-1728*n^4*t^5*H,by unfold M t;ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-1728*n^4*t^5*L,by unfold M t;ring⟩
  · exact Int.modEq_zero_iff_dvd.mpr ⟨(-3*n-72*n^3*t^3)*L,by unfold u t;ring⟩
  · exact Int.modEq_zero_iff_dvd.mpr ⟨6*n*L,by unfold d t;ring⟩
  · exact fun h => (not_le.mpr hd') (Int.le_of_dvd hd (Int.modEq_zero_iff_dvd.mp h))
  · exact Int.modEq_iff_dvd.mpr ⟨n*(216*n^4*t^6+27*n^2*t^3+1),by unfold M u;ring⟩
  exact Int.modEq_iff_dvd.mpr ⟨n*(216*n^4*t^6-27*n^2*t^3+1),by unfold M u d;ring⟩

theorem coprime_of_one {a d : ℤ} (h : a ≡ 1 [ZMOD d]) :
    IsCoprime a d := by
  obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨1,x,by linarith⟩

private theorem RootShifts.extend (h : RootShifts n L H b J k)
    (hn : 0 < n) (hL : 0 < L) :
    ∃ H b J, RootShifts n L H b J (k+1) := by
  obtain ⟨M,u,d,hM,hML,hMH,hU,hD,hD',hu,hu'⟩ := next_roots hn hL h.pos
  let f : ℕ → ℤ := fun i => if i=0 then 0 else M*J (i-1)+d
  have fs (i : ℕ) : f (i+1)=M*J i+d := by simp [f]
  have fb : M*b+u ≡ b [ZMOD H] := by simpa using (hMH.mul_right b).add hU
  have fg (i : ℕ) : f i ≡ J (i-1) [ZMOD H] := by
    cases i
    · simp [f,h.zero,Int.ModEq]
    case succ i => simpa [fs] using (hMH.mul_right (J i)).add hD
  have fx : M*b+u ≡ u [ZMOD M] :=
    Int.modEq_iff_dvd.mpr ⟨-b,by ring⟩
  have fy (i : ℕ) : f (i+1) ≡ d [ZMOD M] :=
    Int.modEq_iff_dvd.mpr ⟨-J i,by rw [fs];ring⟩
  refine ⟨H*M,M*b+u,f,mul_pos h.pos hM,by simpa using h.unit.mul hML,rfl,?_,?_⟩
  · intro i j hj hi
    rw [←Int.modEq_and_modEq_iff_modEq_mul
      (Int.isCoprime_iff_nat_coprime.mp (coprime_of_one hMH).symm)]
    refine ⟨(((fb.add (fg i)).sub (fg j)).pow 3).trans
      (h.pair _ _ (by omega) (by omega)),?_⟩
    cases i with
    | zero =>
      rw [show j=0 by omega,add_sub_cancel_right]
      exact (fx.pow 3).trans hu
    | succ i =>
      cases j with
      | zero =>
        rw [show f 0=0 from rfl,sub_zero]
        exact ((fx.add (fy i)).pow 3).trans hu'
      | succ j =>
        have := ((fx.add (fy i)).sub (fy j)).pow 3
        rw [add_sub_cancel_right] at this
        exact this.trans hu
  intro i j hj hi hh
  obtain ⟨hh1,hh2⟩ := (Int.modEq_and_modEq_iff_modEq_mul
    (Int.isCoprime_iff_nat_coprime.mp (coprime_of_one hMH).symm)).mpr hh
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => exact hD' ((fy i).symm.trans hh2)
    | succ j =>
      exact h.diff i j (by omega) (by omega)
        ((fg (i+1)).symm.trans (hh1.trans (fg (j+1))))

theorem root_shifts (hn : 0 < n) (hL : 0 < L) (k : ℕ) :
    ∃ H b J, RootShifts n L H b J k := by
  induction k with
  | zero =>
    refine ⟨1,0,fun _ => 0,by decide,Int.ModEq.refl _,rfl,?_,?_⟩
    · intro i j _ _
      simp [Int.ModEq]
    intro i j hi hj
    omega
  | succ k ih =>
    obtain ⟨H,b,J,h⟩ := ih
    exact h.extend hn hL

#print axioms root_shifts
end ThreeCubesResearch.ID
