import Dec30IXAbsence

/-! When is X^p-X a sum of two rational cubes? The exact criterion and a polynomial section in the positive case. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

omit [CharP k p] in
lemma F_nonzero : (RatFunc.X^p-RatFunc.X : RatFunc k) ≠ 0 := by
  let ι := algebraMap k[X] (RatFunc k)
  have hi := RatFunc.algebraMap_injective k
  have hf : ι (X^p-X) ≠ 0 := (map_ne_zero_iff ι hi).mpr (f_ne p)
  rw [map_sub,map_pow] at hf
  exact hf

variable [IsAlgClosed k]

theorem frobenius_lift (hp : p%3=1) (s : ℕ) (c : k) (hc : c≠0) (x y : RatFunc k) :
    x^3+y^3 ≠ RatFunc.C c * (RatFunc.X^p-RatFunc.X)^(p^s) := by
  intro he
  let F : RatFunc k := RatFunc.X^p-RatFunc.X
  have hp' := Nat.ModEq.pow s (show p ≡ 1 [MOD 3] from hp)
  rw [one_pow] at hp'
  have hu : p^s%3=1 := hp'
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0<3 by decide)
  let w := RatFunc.C d * F^(p^s/3)
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd; exact hc hd.symm
  have hw : w ≠ 0 := mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr hd0)
    (pow_ne_zero _ (F_nonzero p))
  apply artinSchreier p hp (x/w) (y/w)
  rw [div_pow,div_pow,← add_div,he,div_eq_iff (pow_ne_zero _ hw)]
  change RatFunc.C c * F^(p^s) = F * w^3
  unfold w
  rw [mul_pow,← map_pow,hd,←pow_mul,show F^(p^s)=F^(p^s/3*3)*F by rw [← pow_succ,show p^s/3*3+1=p^s by omega]]
  ring

lemma swap :
    ∃ a b : k, a^p=b ∧ b^p=a ∧ a≠b := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (show 0<p-1 by omega)
  have hc0 : c ≠ 0 := by
    intro e
    rw [e,zero_pow (show p-1≠0 by omega)] at hc
    exact one_ne_zero (neg_eq_zero.mp hc.symm)
  have hc' : c^p = -c := by
    rw [← Nat.sub_add_cancel (show 1≤p by omega),pow_succ,hc]
    ring
  have ht : (X^p-X-C c).degree ≠ 0 := by
    have hdeg : (X^p-X-C c).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt,fd]
      rw [fd,natDegree_C];omega
    intro hn
    have h0 : (X^p-X-C c).natDegree=0 := natDegree_eq_of_degree_eq_some hn
    rw [h0] at hdeg
    omega
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ ht
  rw [IsRoot.def,eval_sub,eval_sub,eval_pow,eval_X,eval_C] at ha
  have ha' : a^p=a+c := by linear_combination ha
  refine ⟨a,a+c,ha',?_,?_⟩
  · rw [add_pow_char _ _ p,ha',hc'];ring
  · exact fun h => hc0 (by linear_combination -h)

theorem pair_poly (hp : p%3=2) :
    ∃ A B : k[X], A^3+B^3=X^p-X := by
  obtain ⟨a,b,ha,hb,hab⟩ := swap (k:=k) p
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (a-b)⁻¹ (show 0<3 by decide)
  let d := (p+1)/3
  have hd : d*3=p+1 := by unfold d;omega
  refine ⟨C c*(X+C a)^d,-(C c*(X+C b)^d),?_⟩
  have hid : (X+C a)^(p+1) - (X+C b)^(p+1) = C (a-b)*(X^p-X) := by
    rw [pow_succ,pow_succ,add_pow_char _ _ p,add_pow_char _ _ p,
      ←map_pow,←map_pow,ha,hb,map_sub]
    ring
  rw [neg_pow,show (-1:k[X])^3 = -1 by ring,mul_pow,mul_pow,← pow_mul,← pow_mul,hd,
    neg_one_mul,← sub_eq_add_neg,← mul_sub,hid,←mul_assoc,← map_pow,hc,
    ← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hab),map_one,one_mul]

theorem pair (hp : p%3=2) :
    ∃ x y : RatFunc k, x^3+y^3=RatFunc.X^p-RatFunc.X := by
  obtain ⟨A,B,h⟩ := pair_poly (k:=k) p hp
  let ι := algebraMap k[X] (RatFunc k)
  exact ⟨ι A,ι B,by rw [←map_pow,←map_pow,←map_add,h,map_sub,map_pow];rfl⟩

omit [IsAlgClosed k] in
theorem no_three (h : p=3) (x y : RatFunc k) :
    x^3+y^3 ≠ RatFunc.X^p-RatFunc.X := by
  intro he
  subst p
  rw [←add_pow_char] at he
  let ι := algebraMap k[X] (RatFunc k)
  let u := x+y
  have hi := RatFunc.algebraMap_injective k
  have hne : ι u.denom ≠ 0 := (map_ne_zero_iff ι hi).mpr u.denom_ne_zero
  have hu : ι u.num=u*(ι u.denom) := (div_eq_iff hne).mp u.num_div_denom
  have he' : u.num^3=(X^3-X)*u.denom^3 := by
    apply hi
    change ι _ = ι _
    rw [map_pow,map_mul,map_sub,map_pow,map_pow,hu,mul_pow,show u^3=_ from he];rfl
  have h0 : (3:k)=0 := by simpa using CharP.cast_eq_zero k 3
  have hd := congrArg derivative he'
  rw [derivative_mul,derivative_sub,derivative_pow,derivative_pow,derivative_pow,derivative_X] at hd
  simp [h0,u.denom_ne_zero] at hd

theorem iff_pair :
    (∃ x y : RatFunc k, x^3+y^3=RatFunc.X^p-RatFunc.X) ↔ p%3=2 := by
  refine ⟨?_,pair p⟩
  rintro ⟨x,y,he⟩
  by_contra hp
  rcases show p%3=1 ∨ p%3=0 by omega with h|h
  · exact artinSchreier p h x y he
  exact no_three p (((Fact.out : p.Prime).dvd_iff_eq (show 3≠1 by decide)).mp
    (Nat.dvd_of_mod_eq_zero h)) x y he

#print axioms frobenius_lift
#print axioms pair_poly
#print axioms iff_pair

end

end ThreeCubesResearch.IX.AS
