import Dec27RaySupply
import Dec26GUFlexModuli

/-! A single sign works for all finite and real specifications. -/
namespace ThreeCubesResearch.RayConic
open QuadraticIntegralPairFibers

def TestFamily (n : ℤ) : Prop :=
  ∀ m R : ℕ, 0 < m → 0 < R → (6*m).Coprime R →
    ∃ p l : ℕ, ID.Bases p l ∧ p.Prime ∧ l.Prime ∧ p%3=2 ∧ l%3=2 ∧
    ∀ B K : ℤ, ∀ u v : ℝ, 1/4 ≤ u → u < v → v ≤ 1/3 →
    ∃ q z h : ℤ, K < q ∧ (∃ k : ℕ, q ∣ ((p:ℤ)*l)^k) ∧
      q^2 ≡ 1 [ZMOD (m:ℤ)] ∧ q^2 ≡ 1 [ZMOD (R:ℤ)] ∧ z ≡ B [ZMOD (R:ℤ)] ∧
      u < ((z:ℝ)+q^2)/q^2 ∧ ((z:ℝ)+q^2)/q^2 < v ∧
      Band n (q^2) z q h ∧ Pass n m (q^2) z ∧
      Circle n (q^2) z q 0 2 ∧ Circle n (q^2) z q 0 (-2)

variable {n : ℤ}

theorem universal (hn : ¬∃ y : ℤ, y^3=n)
    (hm : ∀ M : ℤ, 0 < M → ∃ X Z : ℤ, X^3+(1-X)^3+Z^3 ≡ n [ZMOD M]) :
    TestFamily n := by
  intro m R hm' hR co
  have hn' : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  have hp : 0 < 6*m := by positivity
  have hd : 6 ∣ ((↑(6*m)):ℤ) := by push_cast;exact dvd_mul_right _ _
  have he : (m:ℤ) ∣ ((↑(6*m)):ℤ) := by push_cast;exact dvd_mul_left _ _
  have hM : 0 < 6*m*R := by positivity
  have hd' : 6*m ∣ 6*m*R := dvd_mul_right _ _
  have hbig : (↑(6*m):ℤ) ∣ ↑(6*m*R) := Nat.cast_dvd_cast hd'
  have hbig' : (R:ℤ) ∣ ↑(6*m*R) := Nat.cast_dvd_cast (dvd_mul_left _ _)
  obtain ⟨p,l,hb,pp,pl,rp,rl,hp',hl,hc,hu⟩ := make_pair n hn' _ hM
  obtain ⟨X,Z,h⟩ := hm (↑(6*m)) (by exact_mod_cast hp)
  refine ⟨p,l,hb,pp,pl,rp,rl,?_⟩
  intro B K a b ha hab hb'
  have hco : IsCoprime ((↑(6*m)):ℤ) (R:ℤ) := by
    rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  obtain ⟨w,hw,hw'⟩ := GUCone.Approx.crt hco Z B
  have h' := ((Int.ModEq.refl (X^3+(1-X)^3)).add (hw.pow 3)).trans h
  obtain ⟨q,z,r,hq,d,hq1,hz,lo,hi,bnd,ps⟩ :=
    supply hn hd h' hM hd' hb hp' hl hc hu K ha hb' hab
  refine ⟨q,z,r,hq,d,hq1.of_dvd (he.trans hbig),hq1.of_dvd hbig',
    (hz.of_dvd hbig').trans hw',lo,hi,bnd,?_,bnd.mark⟩
  intro i
  obtain ⟨x,hx⟩ := ps i
  exact ⟨x,hx.of_dvd (mul_dvd_mul he (dvd_refl _))⟩

theorem signed_supply (hn : ¬∃ y : ℤ, y^3=n) (h4 : n%9 ≠ 4) (h5 : n%9 ≠ 5) :
    TestFamily n ∨ TestFamily (-n) := by
  rcases unit_sum n with hp|hp
  · refine Or.inl (universal hn ?_)
    intro M hm
    obtain ⟨X,Z,_,h⟩ := GUFlex.Moving.seed hm h4 h5
    rw [hp] at h
    exact ⟨X,Z,h⟩
  refine Or.inr (universal ?_ ?_)
  · rintro ⟨x,hx⟩
    exact hn ⟨-x,by linarith only [hx]⟩
  intro M hm
  obtain ⟨X,Z,_,h⟩ := GUFlex.Moving.seed hm h4 h5
  rw [hp] at h
  exact ⟨-X,-Z,by
    rw [show (-X)^3+(1- -X)^3+(-Z)^3= -(X^3+(-1-X)^3+Z^3) by ring]
    exact h.neg⟩

#print axioms signed_supply
end ThreeCubesResearch.RayConic
