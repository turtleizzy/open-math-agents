import Dec29GridDetScale

/-! A single norm equation on the nine variables of the integral grid. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}

def second (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) : ℚ :=
  ((mul n A (R n B)).t:ℚ)/q.norm

def balance (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) : ℚ :=
  (error n q A B:ℚ)/(3*(q.norm:ℚ)^2)

def value (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) : ℚ :=
  size n (((mul n A (R n B)).s:ℚ)/q.norm) (second n q A B) (balance n q A B)

structure Conditions (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) : Prop where
  ne : q ≠ 0
  col : q ∣ N (n:Eis) B
  linear : q.norm ∣ (mul n A (R n B)).s
  cube : q.norm^3 ∣ n*(mul n A (R n B)).t^3

theorem scaled (h : GridAt n q A B a) :
    Conditions n q A B ∧ value n q A B=27*(n:ℚ)^2*a^6 := by
  have hnq : (q.norm:ℚ)≠0 := by exact_mod_cast (EisensteinResidual.norm_pos h.nonzero).ne'
  refine ⟨⟨h.nonzero,h.div_col,⟨a,h.linear_coeff⟩,by simp [h.quadratic_coeff]⟩,?_⟩
  have h0 : balance n q A B=0 := by simp [balance,error,h.norm_eq]
  have h1 : second n q A B=0 := by simp [second,h.quadratic_coeff]
  unfold value
  rw [h0,h1,h.linear_coeff,Int.cast_mul,mul_div_cancel_left₀ _ hnq]
  unfold size tracePart
  ring

theorem recover (hn : ¬∃ t : ℤ, t^3=n) (h : Conditions n q A B)
    (hs : value n q A B=27*(n:ℚ)^2) :
    GridAt n q A B 1 ∨ GridAt n q A B (-1) := by
  have h0 : n≠0 := fun he => hn ⟨0,by simp [he]⟩
  have hq : (q.norm:ℚ)≠0 := by exact_mod_cast (EisensteinResidual.norm_pos h.ne).ne'
  obtain ⟨a,ha⟩ := h.linear
  obtain ⟨b,hb⟩ := h.cube
  have hi : (n:ℚ)*(second n q A B)^3=b := by
    have e := congrArg (Int.cast (R:=ℚ)) hb
    unfold second
    push_cast at e
    field_simp
    linear_combination e
  unfold value at hs
  rw [ha,Int.cast_mul,mul_div_cancel_left₀ _ hq] at hs
  obtain ⟨hu,ht,hf⟩ := rigid (a:=a) (by exact_mod_cast h0) (rat_non hn)
    ⟨a^3-b,by push_cast; rw [hi]⟩ hs
  have ht' : (mul n A (R n B)).t=0 := by simpa [second,div_eq_zero_iff,hq] using ht
  have hf' : error n q A B=0 := by simpa [balance,div_eq_zero_iff,hq] using hf
  have hg := restore h.ne h.col ha ht' hf'
  rcases hu with rfl|rfl
  · exact Or.inl hg
  exact Or.inr hg

def ExistsAt (n : ℤ) : Prop :=
  ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis),
    q.norm ≤ twistBound n ∧ Conditions n q A B ∧ value n q A B=27*(n:ℚ)^2

theorem pointwise (hn : ¬∃ t : ℤ, t^3=n) :
    IsSumOfThreeCubes n ↔ ExistsAt n := by
  constructor
  · intro h
    obtain ⟨q,A,B,hq,hg⟩ := (NormGrid.pointwise hn).mp h
    obtain ⟨hi,hs⟩ := scaled (at_one.mpr hg)
    exact ⟨q,A,B,hq,hi,by simpa using hs⟩
  rintro ⟨q,A,B,_,h,hs⟩
  rcases recover hn h hs with hg|hg
  · obtain ⟨x,y,z,e⟩ := hg.sound
    exact ⟨x,y,z,by simpa using e.symm⟩
  obtain ⟨x,y,z,e⟩ := hg.sound
  exact ⟨-x,-y,-z,by linear_combination e⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → ExistsAt n := by
  rw [NormGrid.criterion]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hn =>
    (NormGrid.pointwise hn).symm.trans (pointwise hn)

#print axioms scaled
#print axioms recover
#print axioms pointwise
#print axioms criterion

end ThreeCubesResearch.GridDet
