import Dec30NXLifted

/-! A progression in the numerator P fixing the precision of all resulting rows. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift

variable {n M g C₀ D P p b b' l d K σ : ℤ}

structure Stage (n M g C₀ D P B u t a v A j : ℤ) : Prop where
  param : Parameter n g C₀ D P B u t
  shift : SplitShift n g B P t a v A (12*j)
  hit : HitRow n M (x t a v) (c B v) A (12*j)
  dj : M ∣ j

theorem stage (h : Seed n (12*M) g b l d)
    (hp : p=b^2+3*g*d) (hC : C₀=base n g p)
    (hK : K=scale g M) (hb : b' ≡ b [ZMOD K]) (hD : D=bias n g C₀ p b')
    (hP : P ≡ p [ZMOD C₀*(g^12*K)]) :
    ∃ B u t a v A j, Stage n M g C₀ D P B u t a v A j := by
  obtain ⟨B,u,t,f,sb,st⟩ := parameter hC hD hP
  have sp := (hP.of_dvd (dvd_mul_left (g^12*K) C₀)).of_dvd (dvd_mul_left K (g^12))
  rw [hp] at sp
  have htb := st.trans hb
  subst K
  obtain ⟨a,v,hn,cp,cv⟩ := seed_coefficients h sb htb sp
  have cb := coprime_mod sb isCoprime_one_right
  have cg := (coprime_factor cb (show g ∣ scale g M from ⟨36*M,by unfold scale;ring⟩)).symm
  have c2 := (coprime_factor cb (show 2 ∣ scale g M from ⟨18*g*M,by unfold scale;ring⟩)).symm
  have c3 := (coprime_factor cb (show 3 ∣ scale g M from ⟨12*g*M,by unfold scale;ring⟩)).symm
  obtain ⟨A,J,r⟩ := f.finish cg c2 c3 hn cp
  have db := r.seed_displacement (sb.of_dvd (show 12*M ∣ scale g M from dvd_mul_left _ _)) cv
  have bo := sb.of_dvd (show 2 ∣ scale g M from ⟨18*g*M,by unfold scale;ring⟩)
  have hit := r.row bo db
  obtain ⟨j,dj,hj,_⟩ := hit
  subst J
  exact ⟨B,u,t,a,v,A,j,f,r,r.row bo db,dj⟩

theorem choose_bias (hg : 0<g) (hC : 0<C₀) (hK : 0<K) (hn : n≠0)
    (hs : σ^2=1) (p b : ℤ) :
    ∃ b' : ℤ, b' ≡ b [ZMOD K] ∧ 0<σ*n*bias n g C₀ p b' := by
  let a := σ*n*bias n g C₀ p b
  let u := σ*n*(|a|+1)
  refine ⟨b+K*u,Int.modEq_iff_dvd.mpr ⟨-u,by ring⟩,?_⟩
  have e : σ*n*bias n g C₀ p (b+K*u) = a+((σ*n)^2*C₀*g^12*K)*(|a|+1) := by
    unfold u a bias
    ring
  have nz : σ≠0 := by intro z;rw [z] at hs;norm_num at hs
  have f : 0 < (σ*n)^2*C₀*g^12*K := by positivity
  have lt := mul_le_mul_of_nonneg_right (show 1≤(σ*n)^2*C₀*g^12*K by omega)
    (show 0≤|a|+1 by positivity)
  rw [e]
  have := neg_le_abs a
  omega

#print axioms stage
#print axioms choose_bias

end SplitShift

end ThreeCubesResearch.NX
