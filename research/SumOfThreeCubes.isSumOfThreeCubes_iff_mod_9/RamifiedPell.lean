import RamifiedCancellation

/-! Integer cancellation on the old pair-sum fiber `d=1` by a Pell recurrence. -/

namespace ThreeCubesResearch.RamifiedPell
open RamifiedCancellation

def step (p : ℤ×ℤ) : ℤ×ℤ := (1057*p.1+46*p.2+1947,24288*p.1+1057*p.2+44784)

def orbit : ℕ → ℤ×ℤ
  | 0 => (0,17)
  | j+1 => step (step (step (orbit j)))

def eqn (p : ℤ×ℤ) := p.2^2-3*p.2+9=528*p.1^2+2016*p.1+247

/-- Each elementary step is multiplication by a norm-one unit in Q(√33). -/
theorem step_eqn (p : ℤ×ℤ) (h : eqn p) : eqn (step p) := by
  unfold step eqn at *; dsimp; linear_combination h

private theorem orbit_props (j : ℕ) :
    eqn (orbit j) ∧ (orbit j).1≡0 [ZMOD 3] ∧ (orbit j).2≡2 [ZMOD 3] ∧
      (j:ℤ)≤(orbit j).1 ∧ 0≤(orbit j).2 := by
  induction j with
  | zero => unfold eqn orbit; decide
  | succ j ih =>
    obtain ⟨e,s,u,lb,pos⟩ := ih
    refine ⟨step_eqn _ (step_eqn _ (step_eqn _ e)),?_,?_,?_,?_⟩
    all_goals dsimp only [orbit,step] at *
    · change (orbit j).1%3=0 at s; change _%3=0; omega
    · change (orbit j).2%3=2 at u; change _%3=2; omega
    · push_cast; omega
    · omega

/-- Both representations of each positive target are explicit. The original
pair has sum 9, with neither numerator coordinate divisible by 3. -/
theorem witnesses (j : ℕ) :
    let s := (orbit j).1
    let u := (orbit j).2
    let w := s+14
    let n := core u 1 w;
    (j:ℤ) ≤ s ∧ 0<n ∧ n≡3 [ZMOD 9] ∧ ¬3∣u+3 ∧ w≡2 [ZMOD 3] ∧
    27*n=(u+3)^3+(6-u)^3+(3*w)^3 ∧
    n=(-17-8*s)^3+(22+9*s)^3+(-14-6*s)^3 ∧ n=s^3+570*s^2+2604*s+2991 := by
  have ⟨e,s3,u3,lb,_⟩ := orbit_props j
  let s := (orbit j).1
  let u := (orbit j).2
  let n := core u 1 (s+14)
  change (j:ℤ) ≤ s ∧ 0<n ∧ n≡3 [ZMOD 9] ∧ ¬3∣u+3 ∧ s+14≡2 [ZMOD 3] ∧ _ ∧ _
  have ef : u^2-3*u+9=528*s^2+2016*s+247 := e
  have nf : n=s^3+570*s^2+2604*s+2991 := by unfold n core; linear_combination ef
  have s0 : 0 ≤ s := (Int.natCast_nonneg j).trans lb
  have rep : n=(-17-8*s)^3+(22+9*s)^3+(-14-6*s)^3 := by rw [nf]; ring
  have mr : n≡3 [ZMOD 9] := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 s3
    have sk : s= -3*k := by dsimp [s]; omega
    rw [nf,sk]; apply Int.modEq_iff_dvd.2
    exact ⟨3*k^3-570*k^2+868*k-332,by ring⟩
  exact ⟨lb,nf ▸ (by positivity),mr,by change u%3=2 at u3; omega,
    (show (s+14)%3=2 by change s%3=0 at s3; omega),
    by simpa [n,s,u,core] using (norm_identity (orbit j).2 1 ((orbit j).1+14)).symm,rep,nf⟩

end ThreeCubesResearch.RamifiedPell
