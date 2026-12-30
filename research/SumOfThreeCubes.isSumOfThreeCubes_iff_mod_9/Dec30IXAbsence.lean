import Dec30IXContract

/-! The Artin–Schreier polynomial X^p-X is not a sum of two rational cubes when p≡1 mod 3. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

variable [IsAlgClosed k]

theorem impossible (h : ℕ) (hp : p=3*h+1) (A B D : k[X]) (hd : D≠0)
    (he : A^3+B^3=(X^p-X)*D^3) : False := by
  by_cases hc : IsCoprime A D
  · obtain ⟨H,hH⟩ := lift_wr p h hp he hc
    have h' := wr_zero p h hp A B D H hd he (hH.trans (mul_comm _ _))
    obtain ⟨ha,hb⟩ := (coprime p he hc).wronskian_eq_zero_iff.mp h'
    let a := contract p A
    let b := contract p B
    have he' : expand k p (a^3+b^3)=(X^p-X)*D^3 := by
      unfold a b
      rw [map_add,map_pow,map_pow,expand_contract p ha (Fact.out : p.Prime).ne_zero,
        expand_contract p hb (Fact.out : p.Prime).ne_zero,he]
    obtain ⟨E,he0,hlt,he''⟩ := descend p h hp _ D hd he'
    exact impossible h hp a b E he0 he''
  · obtain ⟨a,b,d,hne,hlt,he'⟩ := trim he hd hc
    exact impossible h hp a b d hne he'
termination_by D.natDegree

theorem artinSchreier (hp : p%3=1) (x y : RatFunc k) :
    x^3+y^3 ≠ RatFunc.X^p-RatFunc.X := by
  intro he
  have ht : p=3*(p/3)+1 := by omega
  let ι := algebraMap k[X] (RatFunc k)
  have hi := RatFunc.algebraMap_injective k
  have hne (u : RatFunc k) : ι u.denom ≠ 0 := by
    exact (map_ne_zero_iff ι hi).mpr u.denom_ne_zero
  apply impossible p (p/3) ht (x.num*y.denom) (y.num*x.denom) (x.denom*y.denom)
    (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)
  apply hi
  change ι _ = ι _
  rw [map_add,map_mul,map_pow,map_pow,map_mul,map_mul,map_sub,map_pow,map_pow,map_mul]
  have hX : ι X = RatFunc.X := rfl
  rw [hX,← he]
  have hx : ι x.num=x*(ι x.denom) := (div_eq_iff (hne x)).mp x.num_div_denom
  have hy : ι y.num=y*(ι y.denom) := (div_eq_iff (hne y)).mp y.num_div_denom
  rw [hx,hy]
  ring

#print axioms impossible
#print axioms artinSchreier

end

end ThreeCubesResearch.IX.AS
