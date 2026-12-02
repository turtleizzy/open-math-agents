import SquarefreeRoughAbundance
import SquarefreeRoughTail

/-! Primitive squarefree values of any irreducible binary cubic with coprime endpoint
coefficients, avoiding all primes below a prescribed bound, with at most 42 prime factors. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset PrimeDenominatorForms SquarefreeMertensBlocks SquarefreeCubicParameters SquarefreeCubicDensities

private theorem card_factors (D Y : ℕ) (sq : Squarefree D) (hy : 0<Y) (small : D<Y^43)
    (rough : ∀p∈D.primeFactors,Y≤p) : D.primeFactors.card≤42 := by
  by_contra bigger
  have b : Y^43≤Y^D.primeFactors.card := Nat.pow_le_pow_right hy (by omega)
  have f : Y^D.primeFactors.card≤∏p∈D.primeFactors,p := by
    rw [←prod_const];exact prod_le_prod' rough
  rw [Nat.prod_primeFactors_of_squarefree sq] at f
  exact (Nat.not_lt_of_ge (b.trans f)) small

theorem grid_forty_two (mertens : MertensInput) (a b c d : ℤ) (ha:a≠0) (cop:IsCoprime a d)
    (irr:Irreducible (polynomial a b c d)) (M U V : ℕ) (um : U<M) (vm : V<M)
    (unit : IsCoprime (M:ℤ) (form a b c d U V)) (L : ℕ) :
    ∃u v:ℕ,L<u ∧ L<v ∧ u≡U [MOD M] ∧ v≡V [MOD M] ∧ u.Coprime v ∧ form a b c d u v≠0 ∧ Squarefree (form a b c d u v).natAbs ∧
      (∀p:ℕ,p.Prime → p≤L → ¬(p:ℤ)∣form a b c d u v) ∧ (form a b c d u v).natAbs.primeFactors.card≤42 := by
  obtain ⟨K,sl⟩ := beyond_slopes a b c d ha irr
  let A := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  let H := 8*A*M^3+2*M+2
  let grid := TranslatedCubicRoughGrid.model a b c d cop M U V (by simpa [value,form] using unit)
  obtain ⟨Z,lower,z2,many⟩ := grid_abundance_at mertens a b c d cop grid
    (3*H+32*M^2) (max (L+1) (max K H)) 96 (by decide)
  let X := Z^98
  let Y := Z^7
  let P := H*Z^147
  have zp : 0<Z := by omega
  have hy : 0<Y := pow_pos zp _
  have hx : 0<X := pow_pos zp _
  have hz : Z≤Y := Nat.le_self_pow (by decide) Z
  have cf : H≤Z := (le_max_right K H).trans ((le_max_right _ _).trans lower)
  have YK : K≤Y := (le_max_left K H).trans ((le_max_right _ _).trans (lower.trans hz))
  have LZ : L<Z := (Nat.lt_succ_self L).trans_le ((le_max_left _ _).trans lower)
  have YL : L≤Y := LZ.le.trans hz
  have h2 : 2*M≤H := by dsimp [H];omega
  have top : 2*(M*X)≤P := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul h2 (Nat.pow_le_pow_right zp (by decide : 98≤147))
  have valbound : A*(2*(M*X))^3≤P^2 := by
    have HC : 8*A*M^3≤H^2 := (by dsimp [H];omega : 8*A*M^3≤H).trans (Nat.le_self_pow (by decide) H)
    calc _ = (8*A*M^3)*(Z^147)^2 := by dsimp [X];ring
         _ ≤ H^2*(Z^147)^2 := Nat.mul_le_mul_right _ HC
         _ = _ := by dsimp [P];ring
  have tails : 3*P+4*(8*(M*X)^2/Y)≤(3*H+32*M^2)*Z^195 := by
    have qu : 8*(M*X)^2/Y=8*M^2*Z^189 := by
      rw [show 8*(M*X)^2=(8*M^2*Z^189)*Y by dsimp [X,Y];ring,Nat.mul_div_cancel _ hy]
    rw [qu];dsimp only [P]
    calc _ ≤ 3*(H*Z^195)+4*(8*M^2*Z^195) := by
               gcongr <;> decide
         _ = _ := by ring
  obtain ⟨u,v,hu,hv,ru,rv,uv,nz,sq,sift⟩ := grid_extract_pair a b c d ha irr M U V um vm X Y P hx hy top valbound
    (fun p hp lt => sl p hp (YK.trans_lt lt)) (tails.trans_lt many)
  let D := (form a b c d u v).natAbs
  have height : D<Y^43 := calc
    D≤A*(2*(M*X))^3 := value_natAbs_le a b c d (mem_Ico.mp hu).2.le (mem_Ico.mp hv).2.le
    _ = (8*A*M^3)*Y^42 := by dsimp [X,Y];ring
    _ < Y*Y^42 := Nat.mul_lt_mul_of_pos_right ((show 8*A*M^3<H by dsimp [H];omega).trans_le (cf.trans hz)) (pow_pos hy _)
    _ = _ := by rw [mul_comm,pow_succ Y 42]
  have lowerBox : L<M*X := LZ.trans_le ((Nat.le_self_pow (by decide : 98≠0) Z).trans
    (Nat.le_mul_of_pos_left X (by omega : 0<M)))
  refine ⟨u,v,lowerBox.trans_le (mem_Ico.mp hu).1,lowerBox.trans_le (mem_Ico.mp hv).1,ru,rv,
    uv,nz,sq,fun p hp k => sift p hp (k.trans YL),card_factors D Y sq hy height ?_⟩
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra low
  exact sift p pr (by omega) (Int.natCast_dvd.mpr dv)

theorem forty_two (mertens : MertensInput) (a b c d : ℤ) (ha:a≠0) (cop:IsCoprime a d)
    (irr:Irreducible (polynomial a b c d)) (L : ℕ) :
    ∃u v:ℕ,u.Coprime v ∧ form a b c d u v≠0 ∧ Squarefree (form a b c d u v).natAbs ∧
      (∀p:ℕ,p.Prime → p≤L → ¬(p:ℤ)∣form a b c d u v) ∧ (form a b c d u v).natAbs.primeFactors.card≤42 := by
  obtain ⟨u,v,_,_,_,_,cop,nz,sq,rough,count⟩ := grid_forty_two mertens a b c d ha cop irr
    1 0 0 (by decide) (by decide) isCoprime_one_left L
  exact ⟨u,v,cop,nz,sq,rough,count⟩

#print axioms grid_forty_two
#print axioms forty_two
end ThreeCubesResearch.SquarefreeBonferroni
