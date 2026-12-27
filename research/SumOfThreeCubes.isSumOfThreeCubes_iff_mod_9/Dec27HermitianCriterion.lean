import Dec27HermitianTest
import Dec26GridFixed

/-! Pointwise equivalence and squarefree dilations with one fixed twist. -/
namespace ThreeCubesResearch.NormGrid.Hermitian
open EisensteinResidual QuadraticAlgebra SumOfThreeCubes Factors

variable {n d z : ℤ} {q C : Eis} {A : Vec ℤ} {B : Vec Eis}

private theorem toRow (hq : q ≠ 0) (ec : N (n:Eis) B=q*C)
    (er : mul n A (R n B)=sc q.norm (scaled d z))
    (eb : N n A=q.norm^2*(C.re+C.im))
    (hs : C.re+C.im≠0) (hk : C.re^3+C.im^3+z^3=n*d^3) :
    Row n d z (C.re+C.im) q (compress n A B) := by
  refine ⟨hq,?_,encode (C:=C) hs rfl (by linear_combination -hk) ?_⟩
  · rw [compress,R_mul,R_rot,R_adj,←adj_mul,er]
    apply Vec.ext <;> simp only [adj,sc,scaled] <;> ring
  rw [phase,compress,norm_mul,N_rot,N_adj,ec,eb]
  push_cast
  rw [norm_eis]
  ring

private theorem sum_ne (hn : ¬∃ a : ℤ, a^3=n)
    (h : C.re^3+C.im^3+z^3=n) : C.re+C.im≠0 := by
  intro h0
  apply hn
  refine ⟨z,?_⟩
  rw [pair_cube,h0] at h
  simpa using h

theorem of_lift (hn : ¬∃ a : ℤ, a^3=n) (h : Lift n q A B C z) :
    Row n 1 z (C.re+C.im) q (compress n A B) := by
  exact toRow h.nonzero h.col h.row h.balance (sum_ne hn h.sound) (by simpa using h.sound)

def HasRow (n : ℤ) : Prop :=
  ∃ (q : Eis) (D : Vec Eis) (z S : ℤ), q.norm ≤ twistBound n ∧ Row n 1 z S q D

theorem pointwise (hn : ¬∃ a : ℤ, a^3=n) : IsSumOfThreeCubes n ↔ HasRow n := by
  constructor
  · rintro ⟨x,y,z,h⟩
    obtain ⟨q,A,B,_,_,g,hq,_⟩ := short_lift (C:=pair x y) (z:=z) hn h.symm
    exact ⟨q,_,_,_,hq,of_lift hn g⟩
  rintro ⟨q,D,z,S,_,h⟩
  obtain ⟨x,y,_,e⟩ := h.sound
  exact ⟨x,y,z,by simpa using e.symm⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → HasRow n := by
  constructor
  · exact fun h n ha hn => (pointwise hn).mp ((h n).mpr ha)
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
  by_cases hc : ∃ a : ℤ, a^3=n
  · obtain ⟨a,rfl⟩ := hc
    exact ⟨a,0,0,by simp⟩
  exact (pointwise hc).mpr (h n ha hc)


/-- One twist gives arbitrarily rough squarefree dilations in the class of one
at each prescribed modulus. -/
theorem fixed (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hn : ¬∃ a : ℤ, a^3=n) :
    ∃ q : Eis, q ≠ 0 ∧ q.norm ≤ twistBound n ∧
      ∀ M L : ℕ, 0 < M → ∃ d : ℕ, L+1 < d ∧ Squarefree d ∧ d ≡ 1 [MOD M] ∧
        (∀ p : ℕ, p.Prime → p ∣ d → L < p ∧ ¬(p:ℤ) ∣ n) ∧
        ∃ (D : Vec Eis) (z S : ℤ), Row n d z S q D ∧ IsCoprime (d:ℤ) z := by
  obtain ⟨q,hq,hb,h⟩ := fixed_twist ha hn
  refine ⟨q,hq,hb,?_⟩
  intro M L hM
  obtain ⟨d,hd,hsq,he,hp,A,B,C,z,g,ec,er,hk,cp⟩ := h M L hM
  have eb := g.norm_eq
  rw [out_eq ec] at eb
  simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at eb
  have hs : C.re+C.im≠0 := by
    intro h0
    rw [pair_cube,h0] at hk
    have hv : (d:ℤ) ∣ z^3 := by
      refine ⟨n*(d:ℤ)^2,?_⟩
      linear_combination hk
    have hu := Int.isUnit_iff.mp (cp.pow_right.isUnit_of_dvd hv)
    omega
  exact ⟨d,hd,hsq,he,hp,_,z,_,toRow hq ec er (by linear_combination eb) hs hk,cp⟩

#print axioms fixed

#print axioms criterion
#print axioms pointwise
end ThreeCubesResearch.NormGrid.Hermitian
