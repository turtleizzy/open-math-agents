import SquarefreeSieveFiniteBound
import SquarefreeSieveModulusLevel
import SquarefreeSieveLayers
import SquarefreeEulerProduct

/-! Polynomial-height lower bound on the genuine rough-value census along an explicit tower. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset SquarefreeCubicDensities SquarefreeMertensBlocks

private theorem local_density (a b c d : ℤ) (cop : IsCoprime a d) (p : ℕ) (hp : p.Prime) :
    0≤density a b c d p ∧ density a b c d p<1 ∧ density a b c d p≤3/(p:ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have bp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have bd := local_bound a b c d p cop
  unfold density;rw [rho_pos_mod]
  refine ⟨by positivity,?_,?_⟩
  · apply (div_lt_iff₀ (by positivity)).mpr;simpa using (show ((roots p a b c d).card:ℝ)<(p:ℝ)^2 by exact_mod_cast bd.2)
  · apply (div_le_div_iff₀ (by positivity) bp).mpr
    have z : ((roots p a b c d).card:ℝ)≤3*(p:ℝ) := by exact_mod_cast bd.1
    nlinarith [mul_le_mul_of_nonneg_right z bp.le]

theorem tower_bound (mertens : MertensInput) (a b c d : ℤ) (cop : IsCoprime a d) (e : ℕ) (he:96≤e) :
    ∃ B:ℕ,2≤B ∧ ∃κ:ℝ,0<κ ∧ ∀N:ℕ, let Z := tower B (3*N)
      (∏p∈pool (B^7),p)≤Z →
      κ*(Z:ℝ)^196/(Real.log (Z^7))^3 ≤ ((survivors a b c d (Z^98) (pool (Z^7))).card:ℝ) +
        (Z:ℝ)^96*((3^(3^e)*Z:ℕ):ℝ)*(2*(Z:ℝ)^98+(Z:ℝ)^96) := by
  obtain ⟨B,hB,blocks⟩ := block_mass mertens
  have hb : 0<B := by omega
  have b2 : 2≤B := by omega
  have b7 : B≤B^7 := Nat.le_self_pow (by decide) B
  have bp : 0<B^7 := pow_pos hb _
  let early := pool (B^7)
  let g := density a b c d
  have hpE (p) (hp:p∈early) := local_density a b c d cop p ((mem_pool _ _).mp hp).1
  have earlyPos : 0<∏p∈early,(1-g p) := prod_pos (fun p hp => sub_pos.mpr (hpE p hp).2.1)
  obtain ⟨c₀,hc₀,euler⟩ := euler_lower mertens
  refine ⟨B,b2,(1/20)*(∏p∈early,(1-g p))*c₀,by positivity,?_⟩
  intro N
  let Z := tower B (3*N)
  let X := Z^98
  let P := groupedLayer (B^7) N
  let J := blockSet N
  let R := J.biUnion P
  change (∏p∈early,p)≤Z → _
  intro big
  have zge : B≤Z := by simpa [Z,tower] using tower_mono hb (Nat.zero_le (3*N))
  have zp : 0<Z := hb.trans_le zge
  have cover : early∪R=pool (Z^7) := by
    rw [cover_layers _ _ bp];congr 1;dsimp [Z,tower];rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have ds := small_disjoint (B^7) N bp
  have dj := layers_disjoint (B^7) N bp
  have allprime (p) (h:p∈early∪R) : p.Prime := (mem_pool _ _).mp (cover ▸ h) |>.1
  have lower (j) (_:j∈J) (p) (hp:p∈P j) : (633:ℝ)<p := by
    obtain ⟨_,lo,_⟩ := (mem_layer _ _ _).mp hp
    have ge : B^7≤tower (B^7) (reverseLevel N j) := by simpa [tower] using tower_mono bp (Nat.zero_le (reverseLevel N j))
    exact_mod_cast (hB.trans (b7.trans ge)).trans_lt lo
  have localBig (j) (hj:j∈J) (p) (hp:p∈P j) : 0≤g p ∧ g p≤1/211 := by
    have gl := local_density a b c d cop p (allprime p (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hp⟩)))
    refine ⟨gl.1,gl.2.2.trans ?_⟩
    have low := lower j hj p hp
    apply (div_le_iff₀ (by linarith : 0<(p:ℝ))).mpr;linarith
  have mass (j) (_ : j∈J) : (∑p∈P j,g p)≤21/10 := by
    let l := tower (B^7) (reverseLevel N j)
    have ge : B^7≤l := by simpa [l,tower] using tower_mono bp (Nat.zero_le (reverseLevel N j))
    apply blocks (l:ℝ) (by exact_mod_cast b7.trans ge) (P j) ?_ g
    · intro p hp;exact (local_density a b c d cop p ((mem_layer _ _ _).mp hp).1).2.2
    · dsimp only [P,groupedLayer,layer]
      rw [tower_succ,pool_primesTo,pool_primesTo]
      push_cast;rfl
  have lev (t : Finset ℕ) (ht:t∈(early∪R).powerset)
      (hn : withSmall early R (blockWeight J P cutoffHalf) t≠0) : (∏p∈t,p)≤Z^96 := by
    have h := modulus_level N B hb early P (fun p hp => ((mem_pool _ _).mp hp).1.pos) dj ds
      (fun j hj p hp => layer_cap hj hp) t (mem_powerset.mp ht) hn
    exact h.trans ((Nat.mul_le_mul_right (Z^95) big).trans_eq (by rw [Nat.mul_comm Z (Z^95)];exact (pow_succ Z 95).symm))
  have fin := finite_bound a b c d cop X N early P dj ds allprime (fun p hp => (hpE p hp).2.1.le) localBig mass
      (Z^96) Z e (by omega) (Nat.pow_le_pow_right zp he) lev
  dsimp only at fin
  have ye : (2:ℝ)≤(Z:ℝ)^7 := by exact_mod_cast (b2.trans zge).trans (Nat.le_self_pow (by decide) Z)
  have el := euler ((Z:ℝ)^7) ye R (by
    rw [←Nat.cast_pow,←pool_primesTo,←cover];exact subset_union_right) g (fun p hp => by
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hp
      have gd := localBig j hj p h
      exact ⟨gd.1,gd.2.trans (by norm_num),(local_density a b c d cop p ((mem_layer _ _ _).mp h).1).2.2⟩)
  change (1/20:ℝ)*(∏p∈early,(1-g p))*c₀*(Z:ℝ)^196/(Real.log ((Z:ℝ)^7))^3 ≤ _
  have main := mul_le_mul_of_nonneg_left el (show 0≤(Z:ℝ)^196*(1/20)*(∏p∈early,(1-g p)) by positivity)
  have fe : (X:ℝ)^2=(Z:ℝ)^196 := by dsimp [X];push_cast;ring
  rw [fe,prod_union ds,cover] at fin
  change _≤((survivors a b c d (Z^98) (pool (Z^7))).card:ℝ)+_
  calc _ = ((Z:ℝ)^196*(1/20)*(∏p∈early,(1-g p)))*(c₀/(Real.log ((Z:ℝ)^7))^3) := by ring
       _ ≤ _ := main
       _ = (Z:ℝ)^196*(1/20)*((∏p∈early,(1-g p))*(∏p∈R,(1-g p))) := by ring
       _ ≤ _ := by simpa only [X,g,Nat.cast_pow,Nat.cast_mul] using fin

#print axioms tower_bound
end ThreeCubesResearch.SquarefreeBonferroni
