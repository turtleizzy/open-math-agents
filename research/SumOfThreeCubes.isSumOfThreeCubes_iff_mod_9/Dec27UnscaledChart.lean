import Dec27UnscaledSeed
import Dec27UnscaledProgression

/-! A sextic progression with the two prescribed units at each finite precision. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

structure Chart (n m d q c l G t₀ a b e f : ℤ) : Prop where
  hn : n≠0
  sc : Scale n d q c
  np : P c l ≠ 0
  nl : L c l ≠ 0
  ng : G ≠ 0
  good : ∀ t : ℤ, t ≡ t₀ [ZMOD G] →
    ∃ S : ℤ, P c l * S = q*top d q c l t ∧ Seed n S m a b e f

variable {n m d q c l v w u : ℤ}

private theorem choose_l (sc : Scale n d q c) {k : ℕ} (hk : k≠0)
    (hu : u≠0) (co : IsCoprime 3 u) (hv : 3∣q*v) :
    ∃ l : ℤ, l ≡ v [ZMOD 3^k] ∧ l ≡ 0 [ZMOD u] ∧ L c l ≠ 0 ∧ P c l ≠ 0 ∧
      IsCoprime (3^k*u) (P c l) := by
  have ht : (3:ℤ)∣3^k := dvd_pow_self _ hk
  obtain ⟨z,hz,zu⟩ := crt (show IsCoprime (3^k) u from co.pow_left) v 0
  obtain ⟨l,nl,el,ul⟩ : ∃ l : ℤ, l≠0 ∧ l ≡ v [ZMOD 3^k] ∧ l ≡ 0 [ZMOD u] := by
    by_cases h : z=0
    · subst z
      exact ⟨3^k*u,mul_ne_zero (by positivity) hu,
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ u)).trans hz,
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)⟩
    exact ⟨z,h,hz,zu⟩
  obtain ⟨r,p,_,_⟩ := sc.base (((el.of_dvd ht).mul_left q).dvd_iff.mpr hv)
  have pu : P c l ≡ 1 [ZMOD u] := by simpa [P,rho] using (params (c:=c) ul).1
  refine ⟨l,el,ul,?_,?_,(coprime_mod p isCoprime_one_right).pow_left.mul_left
    (coprime_mod pu isCoprime_one_right)⟩
  · have h1 : rho c l-1≠0 := by unfold Int.ModEq at r;omega
    exact mul_ne_zero (mul_ne_zero (by decide) nl) h1
  unfold Int.ModEq at p
  omega

theorem chart (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0) :
    ∃ d q c l G t₀ a b e f : ℤ, Chart n m d q c l G t₀ a b e f := by
  obtain ⟨k,U,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr hm) 3 (by decide)
  have uk : U≠0 := fun bad => (Int.natAbs_ne_zero.mpr hm) (by rw [he,bad,mul_zero])
  have cu : IsCoprime 3 (U:ℤ) := three (by exact_mod_cast hu)
  have nu : (U:ℤ)≠0 := by exact_mod_cast uk
  obtain ⟨d,q,c,w,v,a,b,e,f,sc,hv,hfit,F⟩ := prepared h4 h5 U uk hu (k+1)
  obtain ⟨l,el,ul,nl,np,co⟩ := choose_l sc (Nat.succ_ne_zero k) nu cu hv
  let M : ℤ := 3^(k+1)*U
  have hm3 : 3∣M := dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero _)) _
  obtain ⟨t₀,act⟩ := sc.parameter hm3 co
  have dm : m∣M := by
    have g : m∣(m.natAbs:ℤ) := by simp
    rw [he] at g
    push_cast at g
    exact g.trans (mul_dvd_mul_right (pow_dvd_pow (3:ℤ) (Nat.le_succ k)) (U:ℤ))
  have ng : M≠0 := mul_ne_zero (by positivity) nu
  refine ⟨d,q,c,l,M*P c l,t₀,a,b,e,f,hn,sc,np,nl,mul_ne_zero ng np,fun t ht => ?_⟩
  obtain ⟨et,S,hS⟩ := act t ht
  refine ⟨S,hS,Seed.across (F S ?_ ?_) (Int.ModEq.refl _) dm⟩
  · apply cancel co.of_mul_left_left
    rw [hS,mul_left_comm (P c l)]
    apply Int.ModEq.mul_left
    exact (top_congr el (et.of_dvd (dvd_mul_right _ _))).trans
      (hfit.symm.trans (((params el).1.mul_right w).symm))
  apply cancel co.of_mul_left_right
  rw [hS]
  have g : P c l ≡ 1 [ZMOD (U:ℤ)] := by simpa [P,rho] using (params (c:=c) ul).1
  have j : top d q c l t ≡ d [ZMOD (U:ℤ)] := by
    simpa [top,mid,L,rho,P] using
      (top_congr (d:=d) (c:=c) (q:=q) ul (et.of_dvd (dvd_mul_left _ _)))
  refine (j.mul_left q).trans ?_
  rw [mul_comm q d,←sc.eq]
  simpa using (g.mul_right n).symm

#print axioms chart
end ThreeCubesResearch.Unscaled
