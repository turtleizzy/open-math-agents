import CubicHarmonicTower

/-! Uniform choice of the roughness cutoff at any sufficiently large scale.
For X=t^7000 the same local survival V compares every good root lattice,
with an absolute relative error at most 1/40. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicCalibration
open Finset Real SquarefreeBonferroni SquarefreeMertensBlocks SquarefreeCubicSlopeLattices
  SquarefreeCubicDensities CubicHarmonicLatticeSieve CubicHarmonicTower
open scoped Classical

private theorem logs_small (A κ : ℝ) (ha : 0≤A) (hk : 0<κ) :
    ∃T:ℕ,2≤T ∧ ∀z:ℝ,(T:ℝ)≤z → A*(log (z^7))^3<κ*z := by
  obtain ⟨t,ht⟩ := exists_nat_gt (720*(343*A)^2/κ^2)
  refine ⟨max 2 t,le_max_left _ _,?_⟩;intro z hz
  have z2 : (2:ℝ)≤z := (by exact_mod_cast le_max_left 2 t : (2:ℝ)≤(max 2 t:ℕ)).trans hz
  have zz : 0<z := by linarith
  have hlog := log_nonneg (by linarith : 1≤z)
  have threshold := (div_lt_iff₀ (by positivity : (0:ℝ)<κ^2)).mp (lt_of_lt_of_le ht (le_trans (by exact_mod_cast le_max_right 2 t) hz))
  have hp := pow_div_factorial_le_exp (log z) hlog 6
  rw [exp_log zz] at hp
  norm_num at hp
  have s : (A*(log (z^7))^3)^2 < (κ*z)^2 := by
    rw [log_pow];push_cast
    calc _ = (343*A)^2*(log z)^6 := by ring
         _ ≤ (343*A)^2*(720*z) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
         _ < _ := by linarith only [mul_lt_mul_of_pos_right threshold zz]
  exact (sq_lt_sq₀ (by rw [log_pow];positivity) (by positivity)).mp s

private theorem tower_large {B : ℕ} (hb:2≤B) (N : ℕ) : N≤tower B (3*N) := by
  have m : N≤2^(3*N) := (show N<2^N from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (show N<2^N from Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left hb N).trans (Nat.pow_le_pow_right (by omega) m))

theorem approximate_tower {B t : ℕ} (hb : 2≤B) (big : B≤t) :
    ∃N:ℕ,tower B (3*N)≤t ∧ t<(tower B (3*N))^8 := by
  have ex : ∃N:ℕ,t<tower B (3*(N+1)) := ⟨t,(Nat.lt_succ_self _).trans_le (tower_large hb _)⟩
  let N := Nat.find ex
  have atN : t<tower B (3*(N+1)) := Nat.find_spec ex
  have prior (k : ℕ) (lt : k<N) : tower B (3*(k+1))≤t := le_of_not_gt (Nat.find_min ex lt)
  have near : tower B (3*N)≤t := by
    cases h : N with
    | zero => simpa [tower] using big
    | succ k => exact prior k (by omega)
  refine ⟨N,near,?_⟩
  rwa [show 3*(N+1)=3*N+1+1+1 by omega,tower_succ,tower_succ,tower_succ,
    ←pow_mul,←pow_mul] at atN

theorem scale (mertens : MertensInput) (a b c d : ℤ) (cop : IsCoprime a d) :
    ∃T:ℕ,∀t:ℕ,T≤t → ∃ Z:ℕ, 2≤Z ∧ Z≤t ∧ t<Z^8 ∧
      let S := pool (Z^7)
      let V := ∏l∈S,(1-density a b c d l)
      (1:ℝ)≤Z*V ∧
      ∀ p:ℕ, ∀ _hp : p.Prime, Z^7<p → ∀(r s : ZMod p),
        (∀v:ZMod p,∃z:ℤ×ℤ,residue r z=v ∧ |z.1|≤(t^6600:ℕ) ∧ |z.2|≤(t^6600:ℕ)) →
        ∀ x y:ℤ, let C := (sift a b c d (fiber r s x y (t^7000)) S).card
        let A := (t^7000:ℕ)^2*V
        A/40 ≤ (p:ℝ)*C ∧ (p:ℝ)*C ≤ 21*A := by
  obtain ⟨B,b2,κ,hk,H⟩ := tower_sift mertens a b c d cop
  obtain ⟨L,l2,logs⟩ := logs_small 1 κ (by norm_num) hk
  let D := max B (max L (∏p∈pool (B^7),p))
  refine ⟨max 480 (D^8),?_⟩
  intro t ht
  have t480 : 480≤t := (le_max_left _ _).trans ht
  have Dt : D^8≤t := (le_max_right _ _).trans ht
  have bD : B≤D := le_max_left ..
  have lD : L≤D := (le_max_left _ _).trans (le_max_right _ _)
  have eD : (∏p∈pool (B^7),p)≤D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N,near,far⟩ := approximate_tower b2 (bD.trans ((Nat.le_self_pow (by decide) D).trans Dt))
  let Z := tower B (3*N)
  have dz : D≤Z := by
    by_contra! lt
    exact (not_lt.mpr Dt) ((show t<Z^8 from far).trans_le (Nat.pow_le_pow_left lt.le _))
  have tz : Z≤t := near
  have z2 : 2≤Z := l2.trans (lD.trans dz)
  have tp : 0<t := by omega
  have zR : 0<(Z:ℝ) := by exact_mod_cast (show 0<Z by omega)
  have zge : (1:ℝ)<Z := by exact_mod_cast (show 1<Z by omega)
  let V := ∏l∈pool (Z^7),(1-density a b c d l)
  obtain ⟨prod,counts⟩ := H N (eD.trans dz)
  have logp : 0<log ((Z:ℝ)^7) := by rw [log_pow];exact mul_pos (by norm_num) (log_pos zge)
  have lb : (1:ℝ)≤Z*V := by
    have cut := logs (Z:ℝ) (by exact_mod_cast lD.trans dz)
    have ml : κ≤V*(log ((Z:ℝ)^7))^3 := (div_le_iff₀ (pow_pos logp 3)).mp prod
    apply (le_of_lt <| (mul_lt_mul_iff_left₀ (pow_pos logp 3)).mp ?_)
    linarith only [cut,mul_le_mul_of_nonneg_left ml zR.le]
  refine ⟨Z,z2,tz,far,lb,?_⟩
  intro p hp large r s rep x y
  let X := t^7000
  let R := t^6600
  have Rp : 0<R := pow_pos tp _
  have room : 2*(Z^96*(R+1))≤X := by
    calc _≤2*(t^96*(2*R)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_left tz _) (by omega))
         _=4*t^6696 := by dsimp only [R];rw [show t^6696=t^96*t^6600 by rw [←pow_add]];ring
         _≤t^304*t^6696 := Nat.mul_le_mul_right _ ((show 4≤t by omega).trans (Nat.le_self_pow (by decide) t))
         _=X := (pow_add ..).symm
  have err : 40*(6*(X:ℝ)*(Z^96:ℕ)^2*(R+1))≤(X:ℝ)^2*V := by
    have key : 240*(Z^96)^2*(R+1)*Z ≤X := by
      calc _≤240*(t^96)^2*(2*R)*t := by gcongr <;> omega
           _=480*t^6793 := by dsimp only [R]; rw [show t^6793=(t^96)^2*t^6600*t by rw [←pow_mul,←pow_add,←pow_succ]];ring
           _≤t^207*t^6793 := Nat.mul_le_mul_right _ (t480.trans (Nat.le_self_pow (by decide) t))
           _=X := (pow_add ..).symm
    have kr : 240*((Z:ℝ)^96)^2*((R:ℝ)+1)*Z ≤ X := by exact_mod_cast key
    have v0 : 0≤V := nonneg_of_mul_nonneg_right (by linarith only [lb] : 0≤(Z:ℝ)*V) zR
    push_cast
    calc _ = (X:ℝ)*(240*((Z:ℝ)^96)^2*((R:ℝ)+1))*1 := by ring
         _ ≤ (X:ℝ)*(240*((Z:ℝ)^96)^2*((R:ℝ)+1))*((Z:ℝ)*V) := mul_le_mul_of_nonneg_left lb (by positivity)
         _ = (X:ℝ)*(240*((Z:ℝ)^96)^2*((R:ℝ)+1)*Z)*V := by ring
         _ ≤ (X:ℝ)*(X:ℝ)*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kr (Nat.cast_nonneg X)) v0
         _ = _ := by ring
  have bounds := counts p hp large R r s rep x y X room
  change (1/20:ℝ)*((X:ℝ)^2*V)≤ _ ∧ _≤20*((X:ℝ)^2*V)+_ at bounds
  change (X:ℝ)^2*V/40≤_ ∧ _≤21*((X:ℝ)^2*V)
  constructor <;> linarith only [bounds.1,bounds.2,err, show 0≤6*(X:ℝ)*(Z^96:ℕ)^2*(R+1) by positivity]

#print axioms scale
end ThreeCubesResearch.CubicHarmonicCalibration
