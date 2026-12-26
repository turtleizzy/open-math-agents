import Dec26GridScale
import SquarefreeDenominatorProgressions

/-! On every admissible noncube one fixed twist works for arbitrarily
large squarefree scales that approach one at every finite place. -/
namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra CubicPath

def GoodScale (n : ℤ) (q : Eis) (M L : ℕ) : Prop :=
  ∃ d : ℕ, L+1 < d ∧ Squarefree d ∧ d ≡ 1 [MOD M] ∧
    (∀ p : ℕ, p.Prime → p ∣ d → L < p ∧ ¬(p:ℤ) ∣ n) ∧
    ∃ (A : Vec ℤ) (B : Vec Eis) (C : Eis) (z : ℤ),
      GridAt n q A B d ∧ N (n:Eis) B = q*C ∧
      mul n A (R n B) = sc q.norm (scaled d z) ∧
      C.re^3+C.im^3+z^3=n*(d:ℤ)^3 ∧ IsCoprime (d:ℤ) z

private theorem available {n : ℤ}
    (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hn : ¬∃ a : ℤ, a^3=n)
    (M L : ℕ) (hm : 0 < M) :
    ∃ q : Eis, q ≠ 0 ∧ q.norm ≤ twistBound n ∧ GoodScale n q M L := by
  have hn0 : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  obtain ⟨d,W,hl,hs,hd,hw,he,⟨i,hi⟩,hp⟩ :=
    SquarefreeDenominatorProgressions.every_unit_class ha hm.ne'
      (isCoprime_one_right (x:=(M:ℤ))) (L+1)
  unfold On at he
  rw [hw] at he
  obtain ⟨C,z,hz,hc⟩ : ∃ (C : Eis) (z : ℤ),
      C.re^3+C.im^3+z^3=n*(d:ℤ)^3 ∧ IsCoprime (d:ℤ) z := by
    fin_cases i
    · exact ⟨pair (W 1) (W 2),W 0,by change W 1^3+W 2^3+W 0^3=_; linear_combination he,hi⟩
    · exact ⟨pair (W 2) (W 0),W 1,by change W 2^3+W 0^3+W 1^3=_; linear_combination he,hi⟩
    · exact ⟨pair (W 0) (W 1),W 2,he,hi⟩
  have hne : C ≠ 0 := by
    rintro rfl
    have dv : (d:ℤ) ∣ z^3 := by
      rw [show z^3=n*(d:ℤ)^3 by simpa using hz]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _
    have u := (hc.pow_right (n:=3)).isUnit_of_dvd' (dvd_refl _) dv
    rw [Int.isUnit_iff] at u
    omega
  obtain ⟨q,A,B,hb,hg,he1,he2⟩ := scaled_lift hn hne hc hz
  refine ⟨q,hg.nonzero,hb,d,hl,hs,?_,?_,A,B,C,z,hg,he1,he2,hz,hc⟩
  · exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using hd)
  · intro p pr dv
    obtain ⟨h,h'⟩ := hp p pr dv
    exact ⟨by omega,h' hn0⟩

private theorem finite_menu (K : ℤ) : ∃ S : Finset Eis, ∀ q : Eis, q.norm ≤ K → q ∈ S := by
  classical
  let I := Finset.Icc (-(2*K+1)) (2*K+1)
  refine ⟨(I ×ˢ I).image (fun x => (⟨x.1,x.2⟩ : Eis)),?_⟩
  intro q h
  rw [norm_formula] at h
  refine Finset.mem_image.mpr ⟨(q.re,q.im),Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
  · apply Finset.mem_Icc.mpr
    constructor <;> nlinarith [sq_nonneg (q.re-q.im),sq_nonneg q.im,
      sq_nonneg (q.re+1),sq_nonneg (q.re-1)]
  · apply Finset.mem_Icc.mpr
    constructor <;> nlinarith [sq_nonneg (q.re-q.im),sq_nonneg q.re,
      sq_nonneg (q.im+1),sq_nonneg (q.im-1)]

private theorem weaken {n : ℤ} {q : Eis} {M N L K : ℕ}
    (hm : M ∣ N) (hl : L ≤ K) (h : GoodScale n q N K) : GoodScale n q M L := by
  obtain ⟨d,hd,hs,he,hp,h⟩ := h
  exact ⟨d,by omega,hs,he.of_dvd hm,fun p pr dv =>
    ⟨hl.trans_lt (hp p pr dv).1,(hp p pr dv).2⟩,h⟩

/-- The quantifier over the twist is outside both the modulus and height.
The scales stay squarefree and avoid all primes up to the requested bound. -/
theorem fixed_twist {n : ℤ}
    (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hn : ¬∃ a : ℤ, a^3=n) :
    ∃ q : Eis, q ≠ 0 ∧ q.norm ≤ twistBound n ∧
      ∀ M L : ℕ, 0 < M → GoodScale n q M L := by
  classical
  by_contra h
  push Not at h
  have fail (S : Finset Eis) : ∃ M L : ℕ, 0 < M ∧
      ∀ q ∈ S, q ≠ 0 → q.norm ≤ twistBound n → ¬GoodScale n q M L := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,0,by decide,by simp⟩
    | @insert q S _ ih =>
      obtain ⟨M,L,hM,prev⟩ := ih
      by_cases good : q ≠ 0 ∧ q.norm ≤ twistBound n
      · obtain ⟨N,K,hN,bad⟩ := h q good.1 good.2
        refine ⟨M*N,max L K,Nat.mul_pos hM hN,?_⟩
        intro r hr nr br yes
        rcases Finset.mem_insert.mp hr with rfl|mem
        · exact bad (weaken (dvd_mul_left _ _) (le_max_right _ _) yes)
        · exact prev r mem nr br (weaken (dvd_mul_right _ _) (le_max_left _ _) yes)
      · refine ⟨M,L,hM,?_⟩
        intro r hr nr br yes
        rcases Finset.mem_insert.mp hr with rfl|mem
        · exact good ⟨nr,br⟩
        · exact prev r mem nr br yes
  obtain ⟨S,hs⟩ := finite_menu (twistBound n)
  obtain ⟨M,L,hm,bad⟩ := fail S
  obtain ⟨q,hq,hb,yes⟩ := available ha hn M L hm
  exact bad q (hs q hb) hq hb yes

#print axioms fixed_twist
end ThreeCubesResearch.NormGrid
